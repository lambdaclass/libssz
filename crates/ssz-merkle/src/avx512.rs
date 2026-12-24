//! SHA-256 of two 32-byte nodes on AVX-512, sixteen pairs at a time.
//!
//! The sixteen hashes are independent, so each vector holds the same variable of all of them:
//! lane `l` belongs to pair `l`, and a round is the one of FIPS 180-4 with every operation
//! on 16 lanes. AVX-512 has a rotation and any boolean function of three
//! vectors as one instruction, which is most of what a round is.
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
//! in the thirty-two there are goes to the stack.
//!
//! The code is written to be translated by Aeneas, like `shani.rs`: `while` loops, and only
//! intrinsics that take and return values. The two memory accesses are in `x86.rs`. The caller
//! checks that the CPU has AVX-512 F and BW.

use core::arch::x86_64::{
    __m512i, _mm512_add_epi32, _mm512_broadcast_i32x4, _mm512_extracti32x4_epi32,
    _mm512_inserti32x4, _mm512_ror_epi32, _mm512_set1_epi32, _mm512_shuffle_epi8,
    _mm512_srli_epi32, _mm512_ternarylogic_epi32, _mm512_unpackhi_epi32, _mm512_unpackhi_epi64,
    _mm512_unpacklo_epi32, _mm512_unpacklo_epi64, _mm512_zextsi128_si512, _mm_set_epi32,
};

use crate::shani::{source, K, PAD_WK};
use crate::x86::{half_of, node, node_at, INITIAL_ABCD, INITIAL_EFGH};
use crate::Node;

/// How many pairs a vector holds.
const LANES: usize = 16;

/// Four vectors: four words of each hash, or four of its working variables.
struct Quad {
    x0: __m512i,
    x1: __m512i,
    x2: __m512i,
    x3: __m512i,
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
#[target_feature(enable = "avx512f,avx512bw")]
fn add(x: __m512i, y: __m512i) -> __m512i {
    _mm512_add_epi32(x, y)
}

/// `!x`.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn not(x: __m512i) -> __m512i {
    _mm512_ternarylogic_epi32::<0x55>(x, x, x)
}

/// `x - y` in every lane.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn sub(x: __m512i, y: __m512i) -> __m512i {
    // The compiler turns this into one `vpsubd`. Written so, the proofs need no model of it.
    not(add(not(x), y))
}

/// `x` in every lane.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn splat(x: u32) -> __m512i {
    _mm512_set1_epi32(x as i32)
}

/// `x ^ y ^ z`.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn xor3(x: __m512i, y: __m512i, z: __m512i) -> __m512i {
    _mm512_ternarylogic_epi32::<0x96>(x, y, z)
}

/// Ch of FIPS 180-4 §4.1.2: the bits of `y` where `x` is set, of `z` where it is not.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn choose(x: __m512i, y: __m512i, z: __m512i) -> __m512i {
    _mm512_ternarylogic_epi32::<0xca>(x, y, z)
}

/// Maj of FIPS 180-4 §4.1.2: the bit that at least two of the three have.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn majority(x: __m512i, y: __m512i, z: __m512i) -> __m512i {
    _mm512_ternarylogic_epi32::<0xe8>(x, y, z)
}

/// Σ0 of FIPS 180-4 §4.1.2.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn big_sigma0(x: __m512i) -> __m512i {
    xor3(
        _mm512_ror_epi32::<2>(x),
        _mm512_ror_epi32::<13>(x),
        _mm512_ror_epi32::<22>(x),
    )
}

/// Σ1 of FIPS 180-4 §4.1.2.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn big_sigma1(x: __m512i) -> __m512i {
    xor3(
        _mm512_ror_epi32::<6>(x),
        _mm512_ror_epi32::<11>(x),
        _mm512_ror_epi32::<25>(x),
    )
}

/// σ0 of FIPS 180-4 §4.1.2.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn small_sigma0(x: __m512i) -> __m512i {
    xor3(
        _mm512_ror_epi32::<7>(x),
        _mm512_ror_epi32::<18>(x),
        _mm512_srli_epi32::<3>(x),
    )
}

/// σ1 of FIPS 180-4 §4.1.2.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn small_sigma1(x: __m512i) -> __m512i {
    xor3(
        _mm512_ror_epi32::<17>(x),
        _mm512_ror_epi32::<19>(x),
        _mm512_srli_epi32::<10>(x),
    )
}

/// The four vectors again (they are not `Copy` as a whole).
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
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
#[target_feature(enable = "avx512f,avx512bw")]
fn swap_bytes(x: __m512i) -> __m512i {
    let order = _mm512_broadcast_i32x4(_mm_set_epi32(
        0x0c0d0e0f, 0x08090a0b, 0x04050607, 0x00010203,
    ));
    _mm512_shuffle_epi8(x, order)
}

/// The four words of `k`, each one in every lane.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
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
#[target_feature(enable = "avx512f,avx512bw")]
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
#[target_feature(enable = "avx512f,avx512bw")]
fn transpose(m: Quad) -> Quad {
    let lo01 = _mm512_unpacklo_epi32(m.x0, m.x1);
    let hi01 = _mm512_unpackhi_epi32(m.x0, m.x1);
    let lo23 = _mm512_unpacklo_epi32(m.x2, m.x3);
    let hi23 = _mm512_unpackhi_epi32(m.x2, m.x3);
    Quad {
        x0: _mm512_unpacklo_epi64(lo01, lo23),
        x1: _mm512_unpackhi_epi64(lo01, lo23),
        x2: _mm512_unpacklo_epi64(hi01, hi23),
        x3: _mm512_unpackhi_epi64(hi01, hi23),
    }
}

/// The rows of four pairs: half `half` of nodes `i`, `i + 8`, `i + 16` and `i + 24`.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn row(nodes: &[Node], i: usize, half: usize, zero_hash: &Node) -> __m512i {
    let x = _mm512_zextsi128_si512(half_of(node_at(nodes, i, zero_hash), half));
    let x = _mm512_inserti32x4::<1>(x, half_of(node_at(nodes, i + 8, zero_hash), half));
    let x = _mm512_inserti32x4::<2>(x, half_of(node_at(nodes, i + 16, zero_hash), half));
    _mm512_inserti32x4::<3>(x, half_of(node_at(nodes, i + 24, zero_hash), half))
}

/// Four consecutive words of every pair: those in half `half` of nodes `side`, `side + 2`,
/// `side + 4`, …
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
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
#[target_feature(enable = "avx512f,avx512bw")]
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
///
/// FIPS 180-4 computes `T1` and adds `d` to it for the new `e`. Here `d` goes in first, with what
/// does not depend on `e`, and `T1` is what is left on taking it out. It is one operation more,
/// and the way from one `e` to the next is one shorter: a rotation, a xor and a sum. The same
/// goes for `a`, with `Σ0` added last. The rounds of a hash wait for each other, so that is
/// what the time depends on: 10% less on an AMD Zen 5. Written with sums only, the compiler
/// finds `T1` twice and undoes it.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
#[allow(clippy::too_many_arguments)]
fn round(
    a: __m512i,
    b: __m512i,
    c: __m512i,
    d: __m512i,
    e: __m512i,
    f: __m512i,
    g: __m512i,
    h: __m512i,
    wk: __m512i,
) -> (__m512i, __m512i) {
    let next = add(add(add(d, add(h, wk)), choose(e, f, g)), big_sigma1(e));
    let t1 = sub(next, d);
    (add(add(t1, majority(a, b, c)), big_sigma0(a)), next)
}

/// Four rounds, with `k` the sums of their words and constants, the same in every lane.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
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
#[target_feature(enable = "avx512f,avx512bw")]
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
#[target_feature(enable = "avx512f,avx512bw")]
fn next_word(w16: __m512i, w15: __m512i, w7: __m512i, w2: __m512i) -> __m512i {
    add(add(add(w16, small_sigma0(w15)), w7), small_sigma1(w2))
}

/// Rounds `4 * quad` to `4 * quad + 3`, and the schedule moved four words on.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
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
#[target_feature(enable = "avx512f,avx512bw")]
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
#[target_feature(enable = "avx512f,avx512bw")]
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

/// The sixteen digests: the words of each hash value, big-endian.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn digests(abcd: Quad, efgh: Quad) -> [Node; LANES] {
    let first = transpose(abcd);
    let last = transpose(efgh);
    let (f0, l0) = (swap_bytes(first.x0), swap_bytes(last.x0));
    let (f1, l1) = (swap_bytes(first.x1), swap_bytes(last.x1));
    let (f2, l2) = (swap_bytes(first.x2), swap_bytes(last.x2));
    let (f3, l3) = (swap_bytes(first.x3), swap_bytes(last.x3));
    [
        node(
            _mm512_extracti32x4_epi32::<0>(f0),
            _mm512_extracti32x4_epi32::<0>(l0),
        ),
        node(
            _mm512_extracti32x4_epi32::<0>(f1),
            _mm512_extracti32x4_epi32::<0>(l1),
        ),
        node(
            _mm512_extracti32x4_epi32::<0>(f2),
            _mm512_extracti32x4_epi32::<0>(l2),
        ),
        node(
            _mm512_extracti32x4_epi32::<0>(f3),
            _mm512_extracti32x4_epi32::<0>(l3),
        ),
        node(
            _mm512_extracti32x4_epi32::<1>(f0),
            _mm512_extracti32x4_epi32::<1>(l0),
        ),
        node(
            _mm512_extracti32x4_epi32::<1>(f1),
            _mm512_extracti32x4_epi32::<1>(l1),
        ),
        node(
            _mm512_extracti32x4_epi32::<1>(f2),
            _mm512_extracti32x4_epi32::<1>(l2),
        ),
        node(
            _mm512_extracti32x4_epi32::<1>(f3),
            _mm512_extracti32x4_epi32::<1>(l3),
        ),
        node(
            _mm512_extracti32x4_epi32::<2>(f0),
            _mm512_extracti32x4_epi32::<2>(l0),
        ),
        node(
            _mm512_extracti32x4_epi32::<2>(f1),
            _mm512_extracti32x4_epi32::<2>(l1),
        ),
        node(
            _mm512_extracti32x4_epi32::<2>(f2),
            _mm512_extracti32x4_epi32::<2>(l2),
        ),
        node(
            _mm512_extracti32x4_epi32::<2>(f3),
            _mm512_extracti32x4_epi32::<2>(l3),
        ),
        node(
            _mm512_extracti32x4_epi32::<3>(f0),
            _mm512_extracti32x4_epi32::<3>(l0),
        ),
        node(
            _mm512_extracti32x4_epi32::<3>(f1),
            _mm512_extracti32x4_epi32::<3>(l1),
        ),
        node(
            _mm512_extracti32x4_epi32::<3>(f2),
            _mm512_extracti32x4_epi32::<3>(l2),
        ),
        node(
            _mm512_extracti32x4_epi32::<3>(f3),
            _mm512_extracti32x4_epi32::<3>(l3),
        ),
    ]
}

/// SHA-256 of `nodes[0] ‖ nodes[1]`, `nodes[2] ‖ nodes[3]`, …, sixteen hashes, with
/// `zero_hash` for the nodes past the end.
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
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
#[target_feature(enable = "avx512f,avx512bw")]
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
