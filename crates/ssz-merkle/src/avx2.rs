//! SHA-256 of two 32-byte nodes on AVX2, eight pairs at a time.
//!
//! The eight hashes are independent, so each vector holds the same variable of all of them:
//! lane `l` belongs to pair `l`, and a round is the one of FIPS 180-4 with every operation
//! on 8 lanes. It is for CPUs without the SHA extensions: those that have
//! them are faster with `shani.rs`.
//!
//! The nodes are read sixteen bytes at a time and transposed: four rows, one per pair, become
//! four vectors, one per word. The transposition works inside each block of four lanes, so the
//! blocks of a row are pairs `q`, `q + 4`, …
//!
//! A level whose last group is not full is hashed with the lanes that are left over reading
//! `zero_hash`, and their digests are dropped. It costs the same as a full group, so the caller
//! says from how many pairs on that is worth it.
//!
//! The round constant and the schedule word are added inside the round that uses them. Added
//! four or eight rounds earlier, the sums need registers of their own, and what does not fit
//! in the sixteen there are goes to the stack.
//!
//! The code is written to be translated by Aeneas, like `shani.rs`: `while` loops, and only
//! intrinsics that take and return values. The two memory accesses are in `x86.rs`. The caller
//! checks that the CPU has AVX2.

use core::arch::x86_64::{
    __m256i, _mm256_add_epi32, _mm256_and_si256, _mm256_broadcastsi128_si256,
    _mm256_extracti128_si256, _mm256_or_si256, _mm256_set1_epi32, _mm256_set_m128i,
    _mm256_shuffle_epi8, _mm256_slli_epi32, _mm256_srli_epi32, _mm256_unpackhi_epi32,
    _mm256_unpackhi_epi64, _mm256_unpacklo_epi32, _mm256_unpacklo_epi64, _mm256_xor_si256,
    _mm_set_epi32,
};

use crate::shani::{source, K, PAD_WK};
use crate::x86::{half_of, node, node_at, INITIAL_ABCD, INITIAL_EFGH};
use crate::Node;

/// How many pairs a vector holds.
const LANES: usize = 8;

/// Four vectors: four words of each hash, or four of its working variables.
struct Quad {
    x0: __m256i,
    x1: __m256i,
    x2: __m256i,
    x3: __m256i,
}

/// The working variables and sixteen consecutive words of the schedule, the earliest in `w0`.
struct Stream {
    abcd: Quad,
    efgh: Quad,
    w0: Quad,
    w1: Quad,
    w2: Quad,
    w3: Quad,
}

/// `x + y` in every lane.
#[inline]
#[target_feature(enable = "avx2")]
fn add(x: __m256i, y: __m256i) -> __m256i {
    _mm256_add_epi32(x, y)
}

/// `x` in every lane.
#[inline]
#[target_feature(enable = "avx2")]
fn splat(x: u32) -> __m256i {
    _mm256_set1_epi32(x as i32)
}

/// `x` rotated right `R` bits. `L` is `32 - R`: AVX2 has no rotation.
#[inline]
#[target_feature(enable = "avx2")]
fn rotate<const R: i32, const L: i32>(x: __m256i) -> __m256i {
    _mm256_or_si256(_mm256_srli_epi32::<R>(x), _mm256_slli_epi32::<L>(x))
}

/// `x ^ y ^ z`.
#[inline]
#[target_feature(enable = "avx2")]
fn xor3(x: __m256i, y: __m256i, z: __m256i) -> __m256i {
    _mm256_xor_si256(_mm256_xor_si256(x, y), z)
}

/// Ch of FIPS 180-4 §4.1.2: the bits of `y` where `x` is set, of `z` where it is not.
#[inline]
#[target_feature(enable = "avx2")]
fn choose(x: __m256i, y: __m256i, z: __m256i) -> __m256i {
    _mm256_xor_si256(z, _mm256_and_si256(x, _mm256_xor_si256(y, z)))
}

/// Maj of FIPS 180-4 §4.1.2: the bit that at least two of the three have.
#[inline]
#[target_feature(enable = "avx2")]
fn majority(x: __m256i, y: __m256i, z: __m256i) -> __m256i {
    _mm256_xor_si256(
        y,
        _mm256_and_si256(_mm256_xor_si256(x, y), _mm256_xor_si256(y, z)),
    )
}

/// Σ0 of FIPS 180-4 §4.1.2.
#[inline]
#[target_feature(enable = "avx2")]
fn big_sigma0(x: __m256i) -> __m256i {
    xor3(rotate::<2, 30>(x), rotate::<13, 19>(x), rotate::<22, 10>(x))
}

/// Σ1 of FIPS 180-4 §4.1.2.
#[inline]
#[target_feature(enable = "avx2")]
fn big_sigma1(x: __m256i) -> __m256i {
    xor3(rotate::<6, 26>(x), rotate::<11, 21>(x), rotate::<25, 7>(x))
}

/// σ0 of FIPS 180-4 §4.1.2.
#[inline]
#[target_feature(enable = "avx2")]
fn small_sigma0(x: __m256i) -> __m256i {
    xor3(
        rotate::<7, 25>(x),
        rotate::<18, 14>(x),
        _mm256_srli_epi32::<3>(x),
    )
}

/// σ1 of FIPS 180-4 §4.1.2.
#[inline]
#[target_feature(enable = "avx2")]
fn small_sigma1(x: __m256i) -> __m256i {
    xor3(
        rotate::<17, 15>(x),
        rotate::<19, 13>(x),
        _mm256_srli_epi32::<10>(x),
    )
}

/// The four vectors again (they are not `Copy` as a whole).
#[inline]
#[target_feature(enable = "avx2")]
fn copy_quad(q: &Quad) -> Quad {
    Quad {
        x0: q.x0,
        x1: q.x1,
        x2: q.x2,
        x3: q.x3,
    }
}

/// The bytes of every lane in the opposite order: big-endian to little-endian and back.
#[inline]
#[target_feature(enable = "avx2")]
fn swap_bytes(x: __m256i) -> __m256i {
    let order = _mm256_broadcastsi128_si256(_mm_set_epi32(
        0x0c0d0e0f, 0x08090a0b, 0x04050607, 0x00010203,
    ));
    _mm256_shuffle_epi8(x, order)
}

/// The four words of `k`, each one in every lane.
#[inline]
#[target_feature(enable = "avx2")]
fn splat_quad(k: &[u32; 4]) -> Quad {
    Quad {
        x0: splat(k[0]),
        x1: splat(k[1]),
        x2: splat(k[2]),
        x3: splat(k[3]),
    }
}

/// `x + y` in every lane of the four vectors.
#[inline]
#[target_feature(enable = "avx2")]
fn add_quad(x: Quad, y: Quad) -> Quad {
    Quad {
        x0: add(x.x0, y.x0),
        x1: add(x.x1, y.x1),
        x2: add(x.x2, y.x2),
        x3: add(x.x3, y.x3),
    }
}

/// Each block of four lanes is a row of a 4×4 matrix per vector: its transpose.
#[inline]
#[target_feature(enable = "avx2")]
fn transpose(m: Quad) -> Quad {
    let lo01 = _mm256_unpacklo_epi32(m.x0, m.x1);
    let hi01 = _mm256_unpackhi_epi32(m.x0, m.x1);
    let lo23 = _mm256_unpacklo_epi32(m.x2, m.x3);
    let hi23 = _mm256_unpackhi_epi32(m.x2, m.x3);
    Quad {
        x0: _mm256_unpacklo_epi64(lo01, lo23),
        x1: _mm256_unpackhi_epi64(lo01, lo23),
        x2: _mm256_unpacklo_epi64(hi01, hi23),
        x3: _mm256_unpackhi_epi64(hi01, hi23),
    }
}

/// The rows of two pairs: half `half` of node `i` and of node `i + 8`.
#[inline]
#[target_feature(enable = "avx2")]
fn row(nodes: &[Node], i: usize, half: usize, zero_hash: &Node) -> __m256i {
    _mm256_set_m128i(
        half_of(node_at(nodes, i + 8, zero_hash), half),
        half_of(node_at(nodes, i, zero_hash), half),
    )
}

/// Four consecutive words of every pair: those in half `half` of nodes `side`, `side + 2`,
/// `side + 4`, …
#[inline]
#[target_feature(enable = "avx2")]
fn load_quad(nodes: &[Node], side: usize, half: usize, zero_hash: &Node) -> Quad {
    transpose(Quad {
        x0: swap_bytes(row(nodes, side, half, zero_hash)),
        x1: swap_bytes(row(nodes, side + 2, half, zero_hash)),
        x2: swap_bytes(row(nodes, side + 4, half, zero_hash)),
        x3: swap_bytes(row(nodes, side + 6, half, zero_hash)),
    })
}

/// The initial hash value and the sixteen words of the blocks `nodes[0] ‖ nodes[1]`,
/// `nodes[2] ‖ nodes[3]`, …, with `zero_hash` for the nodes past the end.
#[inline]
#[target_feature(enable = "avx2")]
fn start(nodes: &[Node], zero_hash: &Node) -> Stream {
    Stream {
        abcd: splat_quad(&INITIAL_ABCD),
        efgh: splat_quad(&INITIAL_EFGH),
        w0: load_quad(nodes, 0, 0, zero_hash),
        w1: load_quad(nodes, 0, 1, zero_hash),
        w2: load_quad(nodes, 1, 0, zero_hash),
        w3: load_quad(nodes, 1, 1, zero_hash),
    }
}

/// One round, with `wk` the sum of its word and constant: the new `a` and the new `e`.
#[inline]
#[target_feature(enable = "avx2")]
#[allow(clippy::too_many_arguments)]
fn round(
    a: __m256i,
    b: __m256i,
    c: __m256i,
    d: __m256i,
    e: __m256i,
    f: __m256i,
    g: __m256i,
    h: __m256i,
    wk: __m256i,
) -> (__m256i, __m256i) {
    let t1 = add(add(add(h, wk), choose(e, f, g)), big_sigma1(e));
    let t2 = add(big_sigma0(a), majority(a, b, c));
    (add(t1, t2), add(d, t1))
}

/// Four rounds, with `k` the sums of their words and constants, the same in every lane.
#[inline]
#[target_feature(enable = "avx2")]
fn padding_rounds(abcd: Quad, efgh: Quad, k: &[u32; 4]) -> (Quad, Quad) {
    let (a, b, c, d) = (abcd.x0, abcd.x1, abcd.x2, abcd.x3);
    let (e, f, g, h) = (efgh.x0, efgh.x1, efgh.x2, efgh.x3);
    let (a1, e1) = round(a, b, c, d, e, f, g, h, splat(k[0]));
    let (a2, e2) = round(a1, a, b, c, e1, e, f, g, splat(k[1]));
    let (a3, e3) = round(a2, a1, a, b, e2, e1, e, f, splat(k[2]));
    let (a4, e4) = round(a3, a2, a1, a, e3, e2, e1, e, splat(k[3]));
    (
        Quad {
            x0: a4,
            x1: a3,
            x2: a2,
            x3: a1,
        },
        Quad {
            x0: e4,
            x1: e3,
            x2: e2,
            x3: e1,
        },
    )
}

/// Four rounds, with the words `w` and the constants `k`.
#[inline]
#[target_feature(enable = "avx2")]
fn four_rounds(abcd: Quad, efgh: Quad, w: &Quad, k: &[u32; 4]) -> (Quad, Quad) {
    let (a, b, c, d) = (abcd.x0, abcd.x1, abcd.x2, abcd.x3);
    let (e, f, g, h) = (efgh.x0, efgh.x1, efgh.x2, efgh.x3);
    let (a1, e1) = round(a, b, c, d, e, f, g, h, add(w.x0, splat(k[0])));
    let (a2, e2) = round(a1, a, b, c, e1, e, f, g, add(w.x1, splat(k[1])));
    let (a3, e3) = round(a2, a1, a, b, e2, e1, e, f, add(w.x2, splat(k[2])));
    let (a4, e4) = round(a3, a2, a1, a, e3, e2, e1, e, add(w.x3, splat(k[3])));
    (
        Quad {
            x0: a4,
            x1: a3,
            x2: a2,
            x3: a1,
        },
        Quad {
            x0: e4,
            x1: e3,
            x2: e2,
            x3: e1,
        },
    )
}

/// `W[t]` from `W[t-16]`, `W[t-15]`, `W[t-7]` and `W[t-2]`.
#[inline]
#[target_feature(enable = "avx2")]
fn next_word(w16: __m256i, w15: __m256i, w7: __m256i, w2: __m256i) -> __m256i {
    add(add(add(w16, small_sigma0(w15)), w7), small_sigma1(w2))
}

/// Rounds `4 * quad` to `4 * quad + 3`, and the schedule moved four words on.
#[inline]
#[target_feature(enable = "avx2")]
fn scheduled_quad(s: Stream, quad: usize) -> Stream {
    let (abcd, efgh) = four_rounds(s.abcd, s.efgh, &s.w0, &K[quad]);
    let x0 = next_word(s.w0.x0, s.w0.x1, s.w2.x1, s.w3.x2);
    let x1 = next_word(s.w0.x1, s.w0.x2, s.w2.x2, s.w3.x3);
    let x2 = next_word(s.w0.x2, s.w0.x3, s.w2.x3, x0);
    let x3 = next_word(s.w0.x3, s.w1.x0, s.w3.x0, x1);
    Stream {
        abcd,
        efgh,
        w0: s.w1,
        w1: s.w2,
        w2: s.w3,
        w3: Quad { x0, x1, x2, x3 },
    }
}

/// Rounds 48 to 63, whose sixteen words the stream already holds, and the first block's
/// hash value: the initial one plus the working variables.
#[inline]
#[target_feature(enable = "avx2")]
fn finish_block(s: Stream) -> (Quad, Quad) {
    let (abcd, efgh) = four_rounds(s.abcd, s.efgh, &s.w0, &K[12]);
    let (abcd, efgh) = four_rounds(abcd, efgh, &s.w1, &K[13]);
    let (abcd, efgh) = four_rounds(abcd, efgh, &s.w2, &K[14]);
    let (abcd, efgh) = four_rounds(abcd, efgh, &s.w3, &K[15]);
    (
        add_quad(abcd, splat_quad(&INITIAL_ABCD)),
        add_quad(efgh, splat_quad(&INITIAL_EFGH)),
    )
}

/// The 64 rounds of the padding block, from the hash value of the first.
#[inline]
#[target_feature(enable = "avx2")]
fn padding_block(abcd: Quad, efgh: Quad) -> (Quad, Quad) {
    let (mut abcd, mut efgh) = (abcd, efgh);
    let mut turn = 0;
    while turn < 4 {
        (abcd, efgh) = padding_rounds(abcd, efgh, &PAD_WK[4 * turn]);
        (abcd, efgh) = padding_rounds(abcd, efgh, &PAD_WK[4 * turn + 1]);
        (abcd, efgh) = padding_rounds(abcd, efgh, &PAD_WK[4 * turn + 2]);
        (abcd, efgh) = padding_rounds(abcd, efgh, &PAD_WK[4 * turn + 3]);
        turn += 1;
    }
    (abcd, efgh)
}

/// The eight digests: the words of each hash value, big-endian.
#[inline]
#[target_feature(enable = "avx2")]
fn digests(abcd: Quad, efgh: Quad) -> [Node; LANES] {
    let first = transpose(abcd);
    let last = transpose(efgh);
    let (f0, l0) = (swap_bytes(first.x0), swap_bytes(last.x0));
    let (f1, l1) = (swap_bytes(first.x1), swap_bytes(last.x1));
    let (f2, l2) = (swap_bytes(first.x2), swap_bytes(last.x2));
    let (f3, l3) = (swap_bytes(first.x3), swap_bytes(last.x3));
    [
        node(
            _mm256_extracti128_si256::<0>(f0),
            _mm256_extracti128_si256::<0>(l0),
        ),
        node(
            _mm256_extracti128_si256::<0>(f1),
            _mm256_extracti128_si256::<0>(l1),
        ),
        node(
            _mm256_extracti128_si256::<0>(f2),
            _mm256_extracti128_si256::<0>(l2),
        ),
        node(
            _mm256_extracti128_si256::<0>(f3),
            _mm256_extracti128_si256::<0>(l3),
        ),
        node(
            _mm256_extracti128_si256::<1>(f0),
            _mm256_extracti128_si256::<1>(l0),
        ),
        node(
            _mm256_extracti128_si256::<1>(f1),
            _mm256_extracti128_si256::<1>(l1),
        ),
        node(
            _mm256_extracti128_si256::<1>(f2),
            _mm256_extracti128_si256::<1>(l2),
        ),
        node(
            _mm256_extracti128_si256::<1>(f3),
            _mm256_extracti128_si256::<1>(l3),
        ),
    ]
}

/// SHA-256 of `nodes[0] ‖ nodes[1]`, `nodes[2] ‖ nodes[3]`, …, eight hashes, with
/// `zero_hash` for the nodes past the end.
#[inline]
#[target_feature(enable = "avx2")]
pub(crate) fn hash_pairs(nodes: &[Node], zero_hash: &Node) -> [Node; LANES] {
    let mut s = start(nodes, zero_hash);
    let mut turn = 0;
    while turn < 3 {
        s = scheduled_quad(s, 4 * turn);
        s = scheduled_quad(s, 4 * turn + 1);
        s = scheduled_quad(s, 4 * turn + 2);
        s = scheduled_quad(s, 4 * turn + 3);
        turn += 1;
    }
    let (abcd0, efgh0) = finish_block(s);
    let (abcd, efgh) = padding_block(copy_quad(&abcd0), copy_quad(&efgh0));
    digests(add_quad(abcd, abcd0), add_quad(efgh, efgh0))
}

/// One level of a Merkle tree, as `shani::hash_layer` writes it, but only while at least
/// `min` parents are left: gives back how many were written. `min` is not 0.
///
/// # Panics
///
/// If `level` is shorter than what is written.
#[target_feature(enable = "avx2")]
pub(crate) fn hash_layer(
    below: &[Node],
    level: &mut [Node],
    in_place: bool,
    zero_hash: &Node,
    min: usize,
) -> usize {
    let len = source(in_place, below, level).len();
    let total = len / 2 + len % 2;
    let mut k = 0;
    while total - k >= min {
        let parents = hash_pairs(&source(in_place, below, level)[2 * k..], zero_hash);
        let end = if total - k > LANES { k + LANES } else { total };
        let mut j = 0;
        while k < end {
            level[k] = parents[j];
            k += 1;
            j += 1;
        }
    }
    k
}
