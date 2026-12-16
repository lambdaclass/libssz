//! Eight-way (AVX-512) and four-way (AVX2) `Keccak-f[1600]` 80-byte to 40-byte SHAKE256/320
//! compression on x86-64, for whole levels of a Merkle tree.
//!
//! Lane `j` of every vector belongs to the `j`-th of eight (or four) independent compressions, so
//! each instruction advances all of them; the rounds are the ones of
//! [`crate::keccak40_fast::keccak_permutation_40`]. With AVX-512 the 25 state vectors fit in the
//! 32 `zmm` registers, the column parities and `chi` are one `vpternlogq` per three inputs, and
//! every rotation is one `vprolq`. AVX2 has no rotation and no ternary logic, so the four-way
//! kernel spends about twice the instructions per round for half the states.
//!
//! The nodes of eight pairs are 640 consecutive bytes, eight rows of ten lanes. A transpose turns
//! them into the ten message vectors, and another turns the five output vectors back into eight
//! 40-byte nodes, stored with a five-lane mask.
//!
//! A level is hashed eight pairs at a time. The pairs left over, with the zero sibling of an odd
//! last node, are copied into a buffer on the stack, so a short group never reads or writes past
//! the level; a single leftover pair goes to the scalar kernel, which is faster than eight lanes
//! with seven idle.

use core::arch::x86_64::*;

use crate::keccak40_fast::{self, keccak_permutation_40};
use crate::merkle8526::Node40;

/// Pairs left over at the end of a level, at most this many, that go to the scalar kernel.
const SCALAR_TAIL_MAX: usize = 1;

/// The widest kernel this CPU runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kernel {
    /// Eight states per `zmm` vector.
    Avx512,
    /// Four states per `ymm` vector.
    Avx2,
}

impl Kernel {
    /// The widest kernel this CPU runs, if any.
    #[inline]
    pub(crate) fn detect() -> Option<Kernel> {
        if std::is_x86_feature_detected!("avx512f") {
            Some(Kernel::Avx512)
        } else if std::is_x86_feature_detected!("avx2") {
            Some(Kernel::Avx2)
        } else {
            None
        }
    }
}

/// One level of a Merkle tree: `dst[k]` is the hash of `src[2 * k]` and `src[2 * k + 1]`, or of
/// the last node and `zero` when `len` is odd.
///
/// # Safety
///
/// The CPU runs `kernel`; `src` is valid for reading `len` nodes and `dst` for writing
/// `len.div_ceil(2)`; either `dst == src` or the two do not overlap.
#[inline]
pub(crate) unsafe fn layer(
    kernel: Kernel,
    src: *const Node40,
    dst: *mut Node40,
    len: usize,
    zero: &Node40,
) {
    match kernel {
        Kernel::Avx512 => avx512::layer(src, dst, len, zero),
        Kernel::Avx2 => avx2::layer(src, dst, len, zero),
    }
}

/// `dst[k]` is the hash of the 32-byte chunks `chunks[2 * k]` and `chunks[2 * k + 1]`, each
/// padded with eight zero bytes, for every `k < pairs`.
///
/// # Safety
///
/// The CPU runs `kernel`; `chunks` is valid for reading `2 * pairs` chunks and `dst` for writing
/// `pairs` nodes.
#[inline]
pub(crate) unsafe fn padded32_pairs(
    kernel: Kernel,
    chunks: *const [u8; 32],
    dst: *mut Node40,
    pairs: usize,
) {
    match kernel {
        Kernel::Avx512 => avx512::padded32_pairs(chunks, dst, pairs),
        Kernel::Avx2 => avx2::padded32_pairs(chunks, dst, pairs),
    }
}

/// The leftover pairs of a level, copied with the zero sibling of an odd last node into `buf`.
/// Returns how many pairs that is.
///
/// The `len - 2 * from` leftover nodes, and the zero sibling when there is an odd number of them,
/// must fit in `buf`: `2 * (len - 2 * from).div_ceil(2) <= N`. The callers leave fewer than `N / 2`
/// pairs; the assertion keeps a caller that does not from writing past `buf`.
///
/// # Safety
///
/// `src` is valid for reading `len` nodes, and `2 * from <= len`.
#[inline(always)]
unsafe fn copy_tail<const N: usize>(
    src: *const Node40,
    len: usize,
    from: usize,
    zero: &Node40,
    buf: &mut [Node40; N],
) -> usize {
    let count = len - 2 * from;
    assert!(
        2 * count.div_ceil(2) <= N,
        "{count} leftover nodes do not fit in a buffer of {N}"
    );
    // SAFETY: `src` holds `len` nodes, so the `count` from `2 * from` on are readable, and the
    // assertion above makes `buf` long enough for them; `buf` is a distinct local array.
    core::ptr::copy_nonoverlapping(src.add(2 * from), buf.as_mut_ptr(), count);
    if count % 2 == 1 {
        buf[count] = *zero;
    }
    count.div_ceil(2)
}

/// Eight states per vector.
mod avx512 {
    use super::*;

    #[inline]
    #[target_feature(enable = "avx512f")]
    fn xor(a: __m512i, b: __m512i) -> __m512i {
        _mm512_xor_si512(a, b)
    }

    #[inline]
    #[target_feature(enable = "avx512f")]
    fn xor3(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
        _mm512_ternarylogic_epi64::<0x96>(a, b, c)
    }

    #[inline]
    #[target_feature(enable = "avx512f")]
    fn xor5(a: __m512i, b: __m512i, c: __m512i, d: __m512i, e: __m512i) -> __m512i {
        xor3(xor3(a, b, c), d, e)
    }

    #[inline]
    #[target_feature(enable = "avx512f")]
    fn rotl<const N: i32>(a: __m512i) -> __m512i {
        _mm512_rol_epi64::<N>(a)
    }

    /// `a ^ (!b & c)`.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn chi(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
        _mm512_ternarylogic_epi64::<0xd2>(a, b, c)
    }

    #[inline]
    #[target_feature(enable = "avx512f")]
    fn splat(v: u64) -> __m512i {
        _mm512_set1_epi64(v as i64)
    }

    keccak_permutation_40!(
        #[inline]
        #[target_feature(enable = "avx512f")]
        pub(super) full,
        padded,
        __m512i
    );

    /// The transpose of the 8x8 matrix of 64-bit lanes whose rows are `r`.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn transpose(r: [__m512i; 8]) -> [__m512i; 8] {
        // 128-bit block `i` of `t[2 * p]` is lane `2 * i` of rows `2 * p` and `2 * p + 1`; of
        // `t[2 * p + 1]`, lane `2 * i + 1`.
        let t0 = _mm512_unpacklo_epi64(r[0], r[1]);
        let t1 = _mm512_unpackhi_epi64(r[0], r[1]);
        let t2 = _mm512_unpacklo_epi64(r[2], r[3]);
        let t3 = _mm512_unpackhi_epi64(r[2], r[3]);
        let t4 = _mm512_unpacklo_epi64(r[4], r[5]);
        let t5 = _mm512_unpackhi_epi64(r[4], r[5]);
        let t6 = _mm512_unpacklo_epi64(r[6], r[7]);
        let t7 = _mm512_unpackhi_epi64(r[6], r[7]);
        // Blocks 0 and 1 of both, then blocks 2 and 3 of both.
        const LOW: i32 = 0b01_00_01_00;
        const HIGH: i32 = 0b11_10_11_10;
        let x0 = _mm512_shuffle_i64x2::<LOW>(t0, t2);
        let x1 = _mm512_shuffle_i64x2::<HIGH>(t0, t2);
        let x2 = _mm512_shuffle_i64x2::<LOW>(t1, t3);
        let x3 = _mm512_shuffle_i64x2::<HIGH>(t1, t3);
        let y0 = _mm512_shuffle_i64x2::<LOW>(t4, t6);
        let y1 = _mm512_shuffle_i64x2::<HIGH>(t4, t6);
        let y2 = _mm512_shuffle_i64x2::<LOW>(t5, t7);
        let y3 = _mm512_shuffle_i64x2::<HIGH>(t5, t7);
        // Blocks 0 and 2 of both, then blocks 1 and 3 of both.
        const EVEN: i32 = 0b10_00_10_00;
        const ODD: i32 = 0b11_01_11_01;
        [
            _mm512_shuffle_i64x2::<EVEN>(x0, y0),
            _mm512_shuffle_i64x2::<EVEN>(x2, y2),
            _mm512_shuffle_i64x2::<ODD>(x0, y0),
            _mm512_shuffle_i64x2::<ODD>(x2, y2),
            _mm512_shuffle_i64x2::<EVEN>(x1, y1),
            _mm512_shuffle_i64x2::<EVEN>(x3, y3),
            _mm512_shuffle_i64x2::<ODD>(x1, y1),
            _mm512_shuffle_i64x2::<ODD>(x3, y3),
        ]
    }

    /// The message lanes `a0..a9` of the eight pairs of nodes at `src`.
    ///
    /// # Safety
    ///
    /// `src` is valid for reading 16 nodes.
    #[inline]
    #[target_feature(enable = "avx512f")]
    unsafe fn load_pairs(src: *const Node40) -> [__m512i; 10] {
        let p = src.cast::<u8>();
        let t = transpose([
            _mm512_loadu_si512(p.cast()),
            _mm512_loadu_si512(p.add(80).cast()),
            _mm512_loadu_si512(p.add(160).cast()),
            _mm512_loadu_si512(p.add(240).cast()),
            _mm512_loadu_si512(p.add(320).cast()),
            _mm512_loadu_si512(p.add(400).cast()),
            _mm512_loadu_si512(p.add(480).cast()),
            _mm512_loadu_si512(p.add(560).cast()),
        ]);
        // Lanes 8 and 9 of every pair, two pairs to a 256-bit half.
        let low = _mm512_inserti32x4::<3>(
            _mm512_inserti32x4::<2>(
                _mm512_inserti32x4::<1>(
                    _mm512_castsi128_si512(_mm_loadu_si128(p.add(64).cast())),
                    _mm_loadu_si128(p.add(144).cast()),
                ),
                _mm_loadu_si128(p.add(224).cast()),
            ),
            _mm_loadu_si128(p.add(304).cast()),
        );
        let high = _mm512_inserti32x4::<3>(
            _mm512_inserti32x4::<2>(
                _mm512_inserti32x4::<1>(
                    _mm512_castsi128_si512(_mm_loadu_si128(p.add(384).cast())),
                    _mm_loadu_si128(p.add(464).cast()),
                ),
                _mm_loadu_si128(p.add(544).cast()),
            ),
            _mm_loadu_si128(p.add(624).cast()),
        );
        let even = _mm512_set_epi64(14, 12, 10, 8, 6, 4, 2, 0);
        let odd = _mm512_set_epi64(15, 13, 11, 9, 7, 5, 3, 1);
        [
            t[0],
            t[1],
            t[2],
            t[3],
            t[4],
            t[5],
            t[6],
            t[7],
            _mm512_permutex2var_epi64(low, even, high),
            _mm512_permutex2var_epi64(low, odd, high),
        ]
    }

    /// The lanes `a0..a3, a5..a8` of the eight pairs of 32-byte chunks at `src`.
    ///
    /// # Safety
    ///
    /// `src` is valid for reading 16 chunks.
    #[inline]
    #[target_feature(enable = "avx512f")]
    unsafe fn load_padded32_pairs(src: *const [u8; 32]) -> [__m512i; 8] {
        let p = src.cast::<u8>();
        transpose([
            _mm512_loadu_si512(p.cast()),
            _mm512_loadu_si512(p.add(64).cast()),
            _mm512_loadu_si512(p.add(128).cast()),
            _mm512_loadu_si512(p.add(192).cast()),
            _mm512_loadu_si512(p.add(256).cast()),
            _mm512_loadu_si512(p.add(320).cast()),
            _mm512_loadu_si512(p.add(384).cast()),
            _mm512_loadu_si512(p.add(448).cast()),
        ])
    }

    /// Stores the squeezed lanes `a0..a4` of the eight states as eight nodes at `dst`.
    ///
    /// # Safety
    ///
    /// `dst` is valid for writing 8 nodes.
    #[inline]
    #[target_feature(enable = "avx512f")]
    unsafe fn store_nodes(dst: *mut Node40, a: [__m512i; 5]) {
        let z = _mm512_setzero_si512();
        let nodes = transpose([a[0], a[1], a[2], a[3], a[4], z, z, z]);
        let p = dst.cast::<u8>();
        let mut j = 0;
        while j < 8 {
            _mm512_mask_storeu_epi64(p.add(40 * j).cast(), 0b1_1111, nodes[j]);
            j += 1;
        }
    }

    /// Eight pairs of nodes at `src` into eight nodes at `dst`.
    ///
    /// # Safety
    ///
    /// `src` is valid for reading 16 nodes and `dst` for writing 8; every read happens before
    /// the first write, so they may overlap.
    #[inline]
    #[target_feature(enable = "avx512f")]
    pub(super) unsafe fn pairs_x8(src: *const Node40, dst: *mut Node40) {
        let m = load_pairs(src);
        store_nodes(dst, full(&m));
    }

    /// See [`super::layer`].
    #[target_feature(enable = "avx512f")]
    pub(super) unsafe fn layer(src: *const Node40, dst: *mut Node40, len: usize, zero: &Node40) {
        let pairs = len / 2;
        let mut k = 0;
        while pairs - k >= 8 {
            pairs_x8(src.add(2 * k), dst.add(k));
            k += 8;
        }
        if len == 2 * k {
            return;
        }
        let mut buf = [[0u8; 40]; 16];
        let rest = copy_tail(src, len, k, zero, &mut buf);
        if rest <= SCALAR_TAIL_MAX {
            let mut i = 0;
            while i < rest {
                *dst.add(k + i) = keccak40_fast::compress(&buf[2 * i], &buf[2 * i + 1]);
                i += 1;
            }
        } else {
            let mut out = [[0u8; 40]; 8];
            pairs_x8(buf.as_ptr(), out.as_mut_ptr());
            core::ptr::copy_nonoverlapping(out.as_ptr(), dst.add(k), rest);
        }
    }

    /// See [`super::padded32_pairs`].
    #[target_feature(enable = "avx512f")]
    pub(super) unsafe fn padded32_pairs(chunks: *const [u8; 32], dst: *mut Node40, pairs: usize) {
        let mut k = 0;
        while pairs - k >= 8 {
            store_nodes(dst.add(k), padded(&load_padded32_pairs(chunks.add(2 * k))));
            k += 8;
        }
        let rest = pairs - k;
        if rest == 0 {
            return;
        }
        if rest <= SCALAR_TAIL_MAX {
            let mut i = 0;
            while i < rest {
                *dst.add(k + i) = keccak40_fast::compress_padded32(
                    &*chunks.add(2 * (k + i)),
                    &*chunks.add(2 * (k + i) + 1),
                );
                i += 1;
            }
        } else {
            let mut buf = [[0u8; 32]; 16];
            core::ptr::copy_nonoverlapping(chunks.add(2 * k), buf.as_mut_ptr(), 2 * rest);
            let mut out = [[0u8; 40]; 8];
            store_nodes(out.as_mut_ptr(), padded(&load_padded32_pairs(buf.as_ptr())));
            core::ptr::copy_nonoverlapping(out.as_ptr(), dst.add(k), rest);
        }
    }
}

/// Four states per vector.
mod avx2 {
    use super::*;

    #[inline]
    #[target_feature(enable = "avx2")]
    fn xor(a: __m256i, b: __m256i) -> __m256i {
        _mm256_xor_si256(a, b)
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn xor3(a: __m256i, b: __m256i, c: __m256i) -> __m256i {
        xor(xor(a, b), c)
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn xor5(a: __m256i, b: __m256i, c: __m256i, d: __m256i, e: __m256i) -> __m256i {
        xor(xor(xor(a, b), xor(c, d)), e)
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn rotl<const N: i32>(a: __m256i) -> __m256i {
        let left = _mm256_sllv_epi64(a, _mm256_set1_epi64x(N as i64));
        let right = _mm256_srlv_epi64(a, _mm256_set1_epi64x(64 - N as i64));
        _mm256_or_si256(left, right)
    }

    /// `a ^ (!b & c)`.
    #[inline]
    #[target_feature(enable = "avx2")]
    fn chi(a: __m256i, b: __m256i, c: __m256i) -> __m256i {
        _mm256_xor_si256(a, _mm256_andnot_si256(b, c))
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    fn splat(v: u64) -> __m256i {
        _mm256_set1_epi64x(v as i64)
    }

    keccak_permutation_40!(
        #[inline]
        #[target_feature(enable = "avx2")]
        pub(super) full,
        padded,
        __m256i
    );

    /// Lane `i` of each of the four rows at `rows`.
    ///
    /// # Safety
    ///
    /// Every row is valid for reading `8 * i + 8` bytes.
    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn gather(rows: [*const u8; 4], i: usize) -> __m256i {
        _mm256_set_epi64x(
            core::ptr::read_unaligned(rows[3].add(8 * i).cast::<i64>()),
            core::ptr::read_unaligned(rows[2].add(8 * i).cast::<i64>()),
            core::ptr::read_unaligned(rows[1].add(8 * i).cast::<i64>()),
            core::ptr::read_unaligned(rows[0].add(8 * i).cast::<i64>()),
        )
    }

    /// Stores the squeezed lanes `a0..a4` of the four states as four nodes at `dst`.
    ///
    /// # Safety
    ///
    /// `dst` is valid for writing 4 nodes.
    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn store_nodes(dst: *mut Node40, a: [__m256i; 5]) {
        let mut lanes = [[0u64; 4]; 5];
        let mut i = 0;
        while i < 5 {
            _mm256_storeu_si256(lanes[i].as_mut_ptr().cast(), a[i]);
            i += 1;
        }
        let mut j = 0;
        while j < 4 {
            let mut node = [0u8; 40];
            let mut i = 0;
            while i < 5 {
                node[8 * i..8 * i + 8].copy_from_slice(&lanes[i][j].to_le_bytes());
                i += 1;
            }
            *dst.add(j) = node;
            j += 1;
        }
    }

    /// Four pairs of nodes at `src` into four nodes at `dst`.
    ///
    /// # Safety
    ///
    /// `src` is valid for reading 8 nodes and `dst` for writing 4; every read happens before the
    /// first write, so they may overlap.
    #[inline]
    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn pairs_x4(src: *const Node40, dst: *mut Node40) {
        let p = src.cast::<u8>();
        let rows = [p, p.add(80), p.add(160), p.add(240)];
        let m = [
            gather(rows, 0),
            gather(rows, 1),
            gather(rows, 2),
            gather(rows, 3),
            gather(rows, 4),
            gather(rows, 5),
            gather(rows, 6),
            gather(rows, 7),
            gather(rows, 8),
            gather(rows, 9),
        ];
        store_nodes(dst, full(&m));
    }

    /// Four pairs of 32-byte chunks at `chunks` into four nodes at `dst`.
    ///
    /// # Safety
    ///
    /// `chunks` is valid for reading 8 chunks and `dst` for writing 4 nodes.
    #[inline]
    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn padded32_x4(chunks: *const [u8; 32], dst: *mut Node40) {
        let p = chunks.cast::<u8>();
        let rows = [p, p.add(64), p.add(128), p.add(192)];
        let m = [
            gather(rows, 0),
            gather(rows, 1),
            gather(rows, 2),
            gather(rows, 3),
            gather(rows, 4),
            gather(rows, 5),
            gather(rows, 6),
            gather(rows, 7),
        ];
        store_nodes(dst, padded(&m));
    }

    /// See [`super::layer`].
    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn layer(src: *const Node40, dst: *mut Node40, len: usize, zero: &Node40) {
        let pairs = len / 2;
        let mut k = 0;
        while pairs - k >= 4 {
            pairs_x4(src.add(2 * k), dst.add(k));
            k += 4;
        }
        if len == 2 * k {
            return;
        }
        let mut buf = [[0u8; 40]; 8];
        let rest = copy_tail(src, len, k, zero, &mut buf);
        if rest <= SCALAR_TAIL_MAX {
            let mut i = 0;
            while i < rest {
                *dst.add(k + i) = keccak40_fast::compress(&buf[2 * i], &buf[2 * i + 1]);
                i += 1;
            }
        } else {
            let mut out = [[0u8; 40]; 4];
            pairs_x4(buf.as_ptr(), out.as_mut_ptr());
            core::ptr::copy_nonoverlapping(out.as_ptr(), dst.add(k), rest);
        }
    }

    /// See [`super::padded32_pairs`].
    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn padded32_pairs(chunks: *const [u8; 32], dst: *mut Node40, pairs: usize) {
        let mut k = 0;
        while pairs - k >= 4 {
            padded32_x4(chunks.add(2 * k), dst.add(k));
            k += 4;
        }
        let rest = pairs - k;
        if rest == 0 {
            return;
        }
        if rest <= SCALAR_TAIL_MAX {
            let mut i = 0;
            while i < rest {
                *dst.add(k + i) = keccak40_fast::compress_padded32(
                    &*chunks.add(2 * (k + i)),
                    &*chunks.add(2 * (k + i) + 1),
                );
                i += 1;
            }
        } else {
            let mut buf = [[0u8; 32]; 8];
            core::ptr::copy_nonoverlapping(chunks.add(2 * k), buf.as_mut_ptr(), 2 * rest);
            let mut out = [[0u8; 40]; 4];
            padded32_x4(buf.as_ptr(), out.as_mut_ptr());
            core::ptr::copy_nonoverlapping(out.as_ptr(), dst.add(k), rest);
        }
    }
}

#[cfg(all(test, feature = "eip8526"))]
mod tests {
    use super::*;
    use crate::keccak40::shake256_pair_40;
    use crate::keccak40_fast::tests::{edge_nodes, random_nodes};

    fn kernels() -> Vec<Kernel> {
        let mut kernels = Vec::new();
        if std::is_x86_feature_detected!("avx512f") {
            kernels.push(Kernel::Avx512);
        }
        if std::is_x86_feature_detected!("avx2") {
            kernels.push(Kernel::Avx2);
        }
        kernels
    }

    /// The level above `nodes` by the verified reference, one pair at a time.
    fn reference_level(nodes: &[Node40], zero: &Node40) -> Vec<Node40> {
        nodes
            .chunks(2)
            .map(|pair| shake256_pair_40(&pair[0], pair.get(1).unwrap_or(zero)))
            .collect()
    }

    fn inputs() -> Vec<Node40> {
        let mut nodes = edge_nodes();
        nodes.extend(random_nodes(4096 * 2, 21));
        nodes
    }

    #[test]
    fn avx512_x8_matches_reference() {
        if !std::is_x86_feature_detected!("avx512f") {
            return;
        }
        let nodes = inputs();
        for group in nodes.as_chunks::<16>().0 {
            let mut out = [[0u8; 40]; 8];
            // SAFETY: AVX-512F is present, `group` has 16 nodes and `out` 8.
            unsafe { avx512::pairs_x8(group.as_ptr(), out.as_mut_ptr()) };
            assert_eq!(out.to_vec(), reference_level(group, &[0; 40]));
        }
    }

    #[test]
    fn avx2_x4_matches_reference() {
        if !std::is_x86_feature_detected!("avx2") {
            return;
        }
        let nodes = inputs();
        for group in nodes.as_chunks::<8>().0 {
            let mut out = [[0u8; 40]; 4];
            // SAFETY: AVX2 is present, `group` has 8 nodes and `out` 4.
            unsafe { avx2::pairs_x4(group.as_ptr(), out.as_mut_ptr()) };
            assert_eq!(out.to_vec(), reference_level(group, &[0; 40]));
        }
    }

    #[test]
    fn layer_matches_reference_for_every_length() {
        let nodes = random_nodes(300, 22);
        let zero = random_nodes(1, 23)[0];
        for kernel in kernels() {
            for len in 0..=nodes.len() {
                let expected = reference_level(&nodes[..len], &zero);
                // Copying: a sentinel after the level must survive.
                let mut out = vec![[0xa5u8; 40]; expected.len() + 1];
                // SAFETY: the kernel was detected; the slices have the lengths required.
                unsafe { layer(kernel, nodes.as_ptr(), out.as_mut_ptr(), len, &zero) };
                assert_eq!(&out[..expected.len()], &expected[..], "{kernel:?} {len}");
                assert_eq!(out[expected.len()], [0xa5; 40]);
                // In place: the nodes after the level are left as they were.
                let mut level = nodes[..len].to_vec();
                let p = level.as_mut_ptr();
                // SAFETY: as above, with `dst == src`.
                unsafe { layer(kernel, p, p, len, &zero) };
                assert_eq!(&level[..expected.len()], &expected[..], "{kernel:?} {len}");
                assert_eq!(&level[expected.len()..], &nodes[expected.len()..len]);
            }
        }
    }

    #[test]
    fn padded32_pairs_match_reference() {
        let nodes = random_nodes(2 * 300, 24);
        let chunks: Vec<[u8; 32]> = nodes.iter().map(|n| n[..32].try_into().unwrap()).collect();
        let lifted: Vec<Node40> = chunks
            .iter()
            .map(|c| {
                let mut n = [0u8; 40];
                n[..32].copy_from_slice(c);
                n
            })
            .collect();
        for kernel in kernels() {
            for pairs in 0..=300 {
                let expected = reference_level(&lifted[..2 * pairs], &[0; 40]);
                let mut out = vec![[0xa5u8; 40]; pairs + 1];
                // SAFETY: the kernel was detected; the slices have the lengths required.
                unsafe { padded32_pairs(kernel, chunks.as_ptr(), out.as_mut_ptr(), pairs) };
                assert_eq!(&out[..pairs], &expected[..], "{kernel:?} {pairs}");
                assert_eq!(out[pairs], [0xa5; 40]);
            }
        }
    }
}
