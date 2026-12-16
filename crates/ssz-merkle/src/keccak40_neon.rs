//! Two-, three- and four-way `Keccak-f[1600]` 80-byte to 40-byte SHAKE256/320 compression on
//! AArch64 NEON, for whole levels of a Merkle tree.
//!
//! Lane `j` of every 128-bit vector belongs to the `j`-th of two independent compressions, so
//! each instruction advances both. The rounds are those of
//! `keccak40_fast::keccak_permutation_40`, with round 0 and round 23 cut down the same way, but
//! regrouped for the Arm SHA-3 instructions (`FEAT_SHA3`, part of Armv8.2-A):
//!
//! - `EOR3` XORs three vectors, so a column parity is two instructions.
//! - `RAX1` is `a ^ rotl(b, 1)`, all of `theta`'s `D[x] = C[x - 1] ^ rotl(C[x + 1], 1)`.
//! - `XAR` is `rotr(a ^ b, n)`: `theta`'s XOR of `D` into a lane and the `rho` rotation of that
//!   lane are one instruction. A lane `theta` sets to `D` alone, in round 0, is rotated by an
//!   `XAR` with a zero vector.
//! - `BCAX` is `a ^ (b & !c)`, all of `chi`.
//!
//! A round is then 66 instructions for two states, against about 160 without them. The same
//! rounds without `FEAT_SHA3` run on plain NEON, where a rotation is a shift left and a shift
//! right and insert (`SHL`, `SRI`) and `chi` a bit clear and an XOR (`BIC`, `EOR`).
//!
//! The four-way kernel interleaves two two-way states, 50 state vectors in flight. That is more
//! than the 32 vector registers, so some lanes go to the stack, but each round has twice the
//! independent instructions to issue. On an Apple M3 core it takes about 13% less time per
//! compression than the two-way kernel. With the SHA-3 instructions a level is hashed four pairs
//! at a time, then two.
//!
//! Plain NEON needs about 160 instructions a round for two states and leaves the integer units
//! idle. Its kernel hashes three pairs at a time: two in vectors and a third, with the same
//! rounds, in general-purpose registers. On an Apple M3 core, without the SHA-3 instructions,
//! that is about a fifth less time per compression than the portable scalar kernel, and a
//! quarter less than two pairs in vectors alone. A level is hashed three pairs at a time, then two.
//!
//! The nodes of two pairs are 160 consecutive bytes, two rows of ten lanes: five 16-byte loads per
//! row and a 64-bit zip per vector turn them into the ten message vectors, and the reverse turns
//! the five output vectors into two 40-byte nodes. The pairs left over, with the zero sibling of
//! an odd last node, are copied into a buffer on the stack, so a short group never reads or
//! writes past the level; a single leftover pair goes to [`crate::keccak40_fast::compress`].

use core::arch::aarch64::*;

use crate::keccak40_fast;
use crate::merkle8526::Node40;

/// The kernel this CPU runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kernel {
    /// NEON with the SHA-3 instructions.
    Sha3,
    /// NEON alone, with a third state on the integer units.
    Neon,
}

impl Kernel {
    /// The fastest kernel this CPU runs. NEON is part of every target this module is built for.
    #[inline]
    pub(crate) fn detect() -> Option<Kernel> {
        Some(if sha3_available() {
            Kernel::Sha3
        } else {
            Kernel::Neon
        })
    }
}

/// Whether the CPU has the SHA-3 instructions, asked at run time: `eip8526-simd`, the only
/// feature this module is built with, requires `std`.
#[inline]
pub(crate) fn sha3_available() -> bool {
    std::arch::is_aarch64_feature_detected!("sha3")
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
        Kernel::Sha3 => sha3::layer(src, dst, len, zero),
        Kernel::Neon => plain::layer(src, dst, len, zero),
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
        Kernel::Sha3 => sha3::padded32_pairs(chunks, dst, pairs),
        Kernel::Neon => plain::padded32_pairs(chunks, dst, pairs),
    }
}

/// [`crate::keccak40_fast::compress`] on the SHA-3 instructions.
///
/// # Safety
///
/// The CPU has the SHA-3 instructions ([`sha3_available`]).
#[inline]
pub(crate) unsafe fn compress(left: &Node40, right: &Node40) -> Node40 {
    sha3::compress(left, right)
}

/// [`crate::keccak40_fast::compress_padded32`] on the SHA-3 instructions.
///
/// # Safety
///
/// The CPU has the SHA-3 instructions ([`sha3_available`]).
#[inline]
pub(crate) unsafe fn compress_padded32(left: &[u8; 32], right: &[u8; 32]) -> Node40 {
    sha3::compress_padded32(left, right)
}

/// The 16 bytes at `p` as two 64-bit lanes, the first in lane 0.
///
/// # Safety
///
/// `p` is valid for reading 16 bytes.
#[inline(always)]
unsafe fn load(p: *const u8) -> uint64x2_t {
    vreinterpretq_u64_u8(vld1q_u8(p))
}

/// Stores the two lanes of `v` as 16 bytes at `p`.
///
/// # Safety
///
/// `p` is valid for writing 16 bytes.
#[inline(always)]
unsafe fn store(p: *mut u8, v: uint64x2_t) {
    vst1q_u8(p, vreinterpretq_u8_u64(v))
}

/// Stores the 64-bit lane `v` as 8 bytes at `p`.
///
/// # Safety
///
/// `p` is valid for writing 8 bytes.
#[inline(always)]
unsafe fn store_lane(p: *mut u8, v: uint64x1_t) {
    vst1_u8(p, vreinterpret_u8_u64(v))
}

/// The first `2 * N` 64-bit lanes of the rows at `row0` and `row1`, lane `i` of both in vector
/// `i`: row 0 in lane 0, row 1 in lane 1.
///
/// # Safety
///
/// Both rows are valid for reading `16 * N` bytes: `N` loads of 16 bytes each.
#[inline(always)]
unsafe fn load_rows<const N: usize, const M: usize>(
    row0: *const u8,
    row1: *const u8,
) -> [uint64x2_t; M] {
    const { assert!(M == 2 * N) };
    let mut m = [vdupq_n_u64(0); M];
    let mut i = 0;
    while i < N {
        let r0 = load(row0.add(16 * i));
        let r1 = load(row1.add(16 * i));
        m[2 * i] = vzip1q_u64(r0, r1);
        m[2 * i + 1] = vzip2q_u64(r0, r1);
        i += 1;
    }
    m
}

/// The message lanes `a0..a9` of the two pairs of nodes at `src`.
///
/// # Safety
///
/// `src` is valid for reading 4 nodes.
#[inline(always)]
unsafe fn load_pairs(src: *const Node40) -> [uint64x2_t; 10] {
    let p = src.cast::<u8>();
    load_rows::<5, 10>(p, p.add(80))
}

/// The lanes `a0..a3, a5..a8` of the two pairs of 32-byte chunks at `src`.
///
/// # Safety
///
/// `src` is valid for reading 4 chunks.
#[inline(always)]
unsafe fn load_padded32_pairs(src: *const [u8; 32]) -> [uint64x2_t; 8] {
    let p = src.cast::<u8>();
    load_rows::<4, 8>(p, p.add(64))
}

/// Stores the squeezed lanes `a0..a4` of the two states as two nodes at `dst`.
///
/// # Safety
///
/// `dst` is valid for writing 2 nodes.
#[inline(always)]
unsafe fn store_nodes(dst: *mut Node40, a: [uint64x2_t; 5]) {
    let p = dst.cast::<u8>();
    store(p, vzip1q_u64(a[0], a[1]));
    store(p.add(16), vzip1q_u64(a[2], a[3]));
    store_lane(p.add(32), vget_low_u64(a[4]));
    store(p.add(40), vzip2q_u64(a[0], a[1]));
    store(p.add(56), vzip2q_u64(a[2], a[3]));
    store_lane(p.add(72), vget_high_u64(a[4]));
}

/// The first `N` little-endian 64-bit lanes at `p`.
///
/// # Safety
///
/// `p` is valid for reading `8 * N` bytes.
#[inline(always)]
unsafe fn scalar_lanes<const N: usize>(p: *const u8) -> [u64; N] {
    let mut w = [0u64; N];
    let mut i = 0;
    while i < N {
        w[i] = u64::from_le(core::ptr::read_unaligned(p.add(8 * i).cast::<u64>()));
        i += 1;
    }
    w
}

/// Stores the squeezed lanes `a0..a4` of one state as a node at `dst`.
///
/// # Safety
///
/// `dst` is valid for writing a node.
#[inline(always)]
unsafe fn store_scalar(dst: *mut Node40, a: [u64; 5]) {
    let p = dst.cast::<u8>();
    let mut i = 0;
    while i < 5 {
        core::ptr::write_unaligned(p.add(8 * i).cast::<u64>(), a[i].to_le());
        i += 1;
    }
}

/// The leftover pairs of a level, copied with the zero sibling of an odd last node into `buf`.
/// Returns how many pairs that is.
///
/// The `len - 2 * from` leftover nodes, and the zero sibling when there is an odd number of them,
/// must fit in `buf`: `2 * (len - 2 * from).div_ceil(2) <= N`. The callers leave at most one pair
/// and an odd last node for a buffer of 4; the assertion keeps a caller that does not from
/// writing past `buf`.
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

/// `chi` and `iota` (round constant lane `rc`) of the 25 lanes `b` after `rho` and `pi`.
macro_rules! chi_iota {
    ($b:ident, $rc:expr) => {
        [
            xor(chi($b[0], $b[1], $b[2]), $rc),
            chi($b[1], $b[2], $b[3]),
            chi($b[2], $b[3], $b[4]),
            chi($b[3], $b[4], $b[0]),
            chi($b[4], $b[0], $b[1]),
            chi($b[5], $b[6], $b[7]),
            chi($b[6], $b[7], $b[8]),
            chi($b[7], $b[8], $b[9]),
            chi($b[8], $b[9], $b[5]),
            chi($b[9], $b[5], $b[6]),
            chi($b[10], $b[11], $b[12]),
            chi($b[11], $b[12], $b[13]),
            chi($b[12], $b[13], $b[14]),
            chi($b[13], $b[14], $b[10]),
            chi($b[14], $b[10], $b[11]),
            chi($b[15], $b[16], $b[17]),
            chi($b[16], $b[17], $b[18]),
            chi($b[17], $b[18], $b[19]),
            chi($b[18], $b[19], $b[15]),
            chi($b[19], $b[15], $b[16]),
            chi($b[20], $b[21], $b[22]),
            chi($b[21], $b[22], $b[23]),
            chi($b[22], $b[23], $b[24]),
            chi($b[23], $b[24], $b[20]),
            chi($b[24], $b[20], $b[21]),
        ]
    };
}

/// `theta`'s `D[0..5]` of the state `s`.
macro_rules! theta_d {
    ($s:ident) => {{
        let c0 = xor5($s[0], $s[5], $s[10], $s[15], $s[20]);
        let c1 = xor5($s[1], $s[6], $s[11], $s[16], $s[21]);
        let c2 = xor5($s[2], $s[7], $s[12], $s[17], $s[22]);
        let c3 = xor5($s[3], $s[8], $s[13], $s[18], $s[23]);
        let c4 = xor5($s[4], $s[9], $s[14], $s[19], $s[24]);
        (
            rax(c4, c1),
            rax(c0, c2),
            rax(c1, c3),
            rax(c2, c4),
            rax(c3, c0),
        )
    }};
}

/// Rounds 1 to 22 of the state `s` after round 0, then round 23 reduced to the lanes `a0..a4`
/// that are squeezed; evaluates to those five lanes.
///
/// `b[x + 5 y]` is the lane `pi` moves to row `y`, column `x`: `rotl(s[i] ^ D[i % 5], r)` for the
/// lane `i` and the `rho` offset `r` of that position, one `xar` each.
macro_rules! rounds_1_to_23 {
    ($s:ident) => {{
        let mut round = 1;
        while round < 23 {
            let (d0, d1, d2, d3, d4) = theta_d!($s);
            let b = [
                xor($s[0], d0),
                xar::<44, 20>($s[6], d1),
                xar::<43, 21>($s[12], d2),
                xar::<21, 43>($s[18], d3),
                xar::<14, 50>($s[24], d4),
                xar::<28, 36>($s[3], d3),
                xar::<20, 44>($s[9], d4),
                xar::<3, 61>($s[10], d0),
                xar::<45, 19>($s[16], d1),
                xar::<61, 3>($s[22], d2),
                xar::<1, 63>($s[1], d1),
                xar::<6, 58>($s[7], d2),
                xar::<25, 39>($s[13], d3),
                xar::<8, 56>($s[19], d4),
                xar::<18, 46>($s[20], d0),
                xar::<27, 37>($s[4], d4),
                xar::<36, 28>($s[5], d0),
                xar::<10, 54>($s[11], d1),
                xar::<15, 49>($s[17], d2),
                xar::<56, 8>($s[23], d3),
                xar::<62, 2>($s[2], d2),
                xar::<55, 9>($s[8], d3),
                xar::<39, 25>($s[14], d4),
                xar::<41, 23>($s[15], d0),
                xar::<2, 62>($s[21], d1),
            ];
            $s = chi_iota!(b, splat($crate::keccak40::RC[round]));
            round += 1;
        }
        // Round 23: row 0 after `pi` holds the lanes 0, 6, 12, 18 and 24 after `theta`.
        let (d0, d1, d2, d3, d4) = theta_d!($s);
        let b0 = xor($s[0], d0);
        let b1 = xar::<44, 20>($s[6], d1);
        let b2 = xar::<43, 21>($s[12], d2);
        let b3 = xar::<21, 43>($s[18], d3);
        let b4 = xar::<14, 50>($s[24], d4);
        [
            xor(chi(b0, b1, b2), splat($crate::keccak40::RC[23])),
            chi(b1, b2, b3),
            chi(b2, b3, b4),
            chi(b3, b4, b0),
            chi(b4, b0, b1),
        ]
    }};
}

/// Defines the permutation functions for one lane type.
///
/// The invoking module provides, for its lane type `L`: `xor(L, L)`, `xor3(L, L, L)`,
/// `xor5(L, L, L, L, L)`, `rax(a, b)` (`a ^ rotl(b, 1)`), `xar::<N, M>(a, b)` (`rotl(a ^ b, N)`
/// with `M = 64 - N`), `rot::<N, M>(a)` (`rotl(a, N)`, likewise), `chi(a, b, c)`
/// (`a ^ (!b & c)`) and `splat(u64)`. The generated functions are those of
/// `keccak40_fast::keccak_permutation_40`:
///
/// - `$full(m: &[L; 10]) -> [L; 5]`: the 80-byte message `m` (lanes `a0..a9`).
/// - `$padded(m: &[L; 8]) -> [L; 5]`: lanes `a0..a3, a5..a8`, with `a4 = a9 = 0`.
///
/// In round 0, the thirteen lanes after `a9` are zero but for the SHAKE256 domain/padding byte
/// in `a10`
/// and the final padding bit in `a16`, so `theta` leaves most lanes equal to their column's `D`,
/// and those are only rotated.
macro_rules! neon_permutation_40 {
    ($(#[$attr:meta])* $vis:vis $full:ident, $padded:ident, $L:ty) => {
        /// The permutation of the block `m[0..10] ‖ 0x1f ‖ 0 … ‖ 0x80`, squeezed to 40 bytes.
        $(#[$attr])*
        $vis fn $full(m: &[$L; 10]) -> [$L; 5] {
            let suffix = splat($crate::keccak40_fast::DOMAIN_LANE);
            let pad = splat($crate::keccak40_fast::PAD_LANE);
            let c0 = xor3(m[0], m[5], suffix);
            let c1 = xor3(m[1], m[6], pad);
            let c2 = xor(m[2], m[7]);
            let c3 = xor(m[3], m[8]);
            let c4 = xor(m[4], m[9]);
            let (d0, d1, d2, d3, d4) = (
                rax(c4, c1),
                rax(c0, c2),
                rax(c1, c3),
                rax(c2, c4),
                rax(c3, c0),
            );
            let b = [
                xor(m[0], d0),
                xar::<44, 20>(m[6], d1),
                rot::<43, 21>(d2),
                rot::<21, 43>(d3),
                rot::<14, 50>(d4),
                xar::<28, 36>(m[3], d3),
                xar::<20, 44>(m[9], d4),
                xar::<3, 61>(suffix, d0),
                xar::<45, 19>(pad, d1),
                rot::<61, 3>(d2),
                xar::<1, 63>(m[1], d1),
                xar::<6, 58>(m[7], d2),
                rot::<25, 39>(d3),
                rot::<8, 56>(d4),
                rot::<18, 46>(d0),
                xar::<27, 37>(m[4], d4),
                xar::<36, 28>(m[5], d0),
                rot::<10, 54>(d1),
                rot::<15, 49>(d2),
                rot::<56, 8>(d3),
                xar::<62, 2>(m[2], d2),
                xar::<55, 9>(m[8], d3),
                rot::<39, 25>(d4),
                rot::<41, 23>(d0),
                rot::<2, 62>(d1),
            ];
            let mut s = chi_iota!(b, splat($crate::keccak40::RC[0]));
            rounds_1_to_23!(s)
        }

        /// The permutation with `a4 = a9 = 0`: `m` holds the lanes `a0..a3` and `a5..a8`.
        $(#[$attr])*
        $vis fn $padded(m: &[$L; 8]) -> [$L; 5] {
            let suffix = splat($crate::keccak40_fast::DOMAIN_LANE);
            let pad = splat($crate::keccak40_fast::PAD_LANE);
            let c0 = xor3(m[0], m[4], suffix);
            let c1 = xor3(m[1], m[5], pad);
            let c2 = xor(m[2], m[6]);
            let c3 = xor(m[3], m[7]);
            // `C[4] = a4 ^ a9 = 0`, so `D[0] = rotl(C[1], 1)` and `D[3] = C[2]`.
            let d0 = rot::<1, 63>(c1);
            let d1 = rax(c0, c2);
            let d2 = rax(c1, c3);
            let d3 = c2;
            let d4 = rax(c3, c0);
            let b = [
                xor(m[0], d0),
                xar::<44, 20>(m[5], d1),
                rot::<43, 21>(d2),
                rot::<21, 43>(d3),
                rot::<14, 50>(d4),
                xar::<28, 36>(m[3], d3),
                rot::<20, 44>(d4),
                xar::<3, 61>(suffix, d0),
                xar::<45, 19>(pad, d1),
                rot::<61, 3>(d2),
                xar::<1, 63>(m[1], d1),
                xar::<6, 58>(m[6], d2),
                rot::<25, 39>(d3),
                rot::<8, 56>(d4),
                rot::<18, 46>(d0),
                rot::<27, 37>(d4),
                xar::<36, 28>(m[4], d0),
                rot::<10, 54>(d1),
                rot::<15, 49>(d2),
                rot::<56, 8>(d3),
                xar::<62, 2>(m[2], d2),
                xar::<55, 9>(m[7], d3),
                rot::<39, 25>(d4),
                rot::<41, 23>(d0),
                rot::<2, 62>(d1),
            ];
            let mut s = chi_iota!(b, splat($crate::keccak40::RC[0]));
            rounds_1_to_23!(s)
        }
    };
}

/// Defines `layer` and `padded32_pairs` of one kernel from its group functions, widest first:
/// `(width, pairs, padded32)` hashes `width` pairs of nodes, or of 32-byte chunks. The last group
/// is two pairs wide.
macro_rules! level_functions {
    ($feature:literal, $(($width:literal, $pairs:ident, $padded32:ident)),+) => {
        /// See [`super::layer`].
        #[target_feature(enable = $feature)]
        pub(in crate::keccak40_neon) unsafe fn layer(
            src: *const Node40,
            dst: *mut Node40,
            len: usize,
            zero: &Node40,
        ) {
            let pairs = len / 2;
            let mut k = 0;
            $(
                while pairs - k >= $width {
                    $pairs(src.add(2 * k), dst.add(k));
                    k += $width;
                }
            )+
            if len == 2 * k {
                return;
            }
            // At most one pair and an odd last node are left.
            let mut buf = [[0u8; 40]; 4];
            let rest = copy_tail(src, len, k, zero, &mut buf);
            if rest == 1 {
                *dst.add(k) = keccak40_fast::compress(&buf[0], &buf[1]);
            } else {
                let mut out = [[0u8; 40]; 2];
                pairs_x2(buf.as_ptr(), out.as_mut_ptr());
                core::ptr::copy_nonoverlapping(out.as_ptr(), dst.add(k), 2);
            }
        }

        /// See [`super::padded32_pairs`].
        #[target_feature(enable = $feature)]
        pub(in crate::keccak40_neon) unsafe fn padded32_pairs(
            chunks: *const [u8; 32],
            dst: *mut Node40,
            pairs: usize,
        ) {
            let mut k = 0;
            $(
                while pairs - k >= $width {
                    $padded32(chunks.add(2 * k), dst.add(k));
                    k += $width;
                }
            )+
            if k < pairs {
                *dst.add(k) = keccak40_fast::compress_padded32(
                    &*chunks.add(2 * k),
                    &*chunks.add(2 * k + 1),
                );
            }
        }
    };
}

/// Two states per vector, on the SHA-3 instructions.
mod sha3 {
    use super::*;

    #[inline]
    #[target_feature(enable = "neon,sha3")]
    fn xor(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        veorq_u64(a, b)
    }

    #[inline]
    #[target_feature(enable = "neon,sha3")]
    fn xor3(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
        veor3q_u64(a, b, c)
    }

    #[inline]
    #[target_feature(enable = "neon,sha3")]
    fn xor5(
        a: uint64x2_t,
        b: uint64x2_t,
        c: uint64x2_t,
        d: uint64x2_t,
        e: uint64x2_t,
    ) -> uint64x2_t {
        veor3q_u64(veor3q_u64(a, b, c), d, e)
    }

    /// `a ^ rotl(b, 1)`.
    #[inline]
    #[target_feature(enable = "neon,sha3")]
    fn rax(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        vrax1q_u64(a, b)
    }

    /// `rotl(a ^ b, N)`, as the right rotation by `M = 64 - N`.
    #[inline]
    #[target_feature(enable = "neon,sha3")]
    fn xar<const N: i32, const M: i32>(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        const { assert!(N + M == 64) };
        vxarq_u64::<M>(a, b)
    }

    /// `rotl(a, N)`, with `M = 64 - N`.
    #[inline]
    #[target_feature(enable = "neon,sha3")]
    fn rot<const N: i32, const M: i32>(a: uint64x2_t) -> uint64x2_t {
        xar::<N, M>(a, vdupq_n_u64(0))
    }

    /// `a ^ (!b & c)`.
    #[inline]
    #[target_feature(enable = "neon,sha3")]
    fn chi(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
        vbcaxq_u64(a, c, b)
    }

    #[inline]
    #[target_feature(enable = "neon,sha3")]
    fn splat(v: u64) -> uint64x2_t {
        vdupq_n_u64(v)
    }

    neon_permutation_40!(
        #[inline]
        #[target_feature(enable = "neon,sha3")]
        full,
        padded,
        uint64x2_t
    );

    /// Two pairs of nodes at `src` into two nodes at `dst`.
    ///
    /// # Safety
    ///
    /// `src` is valid for reading 4 nodes and `dst` for writing 2; every read happens before the
    /// first write, so they may overlap.
    #[inline]
    #[target_feature(enable = "neon,sha3")]
    pub(super) unsafe fn pairs_x2(src: *const Node40, dst: *mut Node40) {
        let m = load_pairs(src);
        store_nodes(dst, full(&m));
    }

    /// Two pairs of 32-byte chunks at `chunks` into two nodes at `dst`.
    ///
    /// # Safety
    ///
    /// `chunks` is valid for reading 4 chunks and `dst` for writing 2 nodes.
    #[inline]
    #[target_feature(enable = "neon,sha3")]
    pub(super) unsafe fn padded32_x2(chunks: *const [u8; 32], dst: *mut Node40) {
        let m = load_padded32_pairs(chunks);
        store_nodes(dst, padded(&m));
    }

    /// The 64-bit lane at bytes `8 * i..8 * i + 8` of `bytes`, in both lanes of a vector.
    #[inline]
    #[target_feature(enable = "neon,sha3")]
    fn dup_lane(bytes: &[u8], i: usize) -> uint64x2_t {
        let mut lane = [0u8; 8];
        lane.copy_from_slice(&bytes[8 * i..8 * i + 8]);
        vdupq_n_u64(u64::from_le_bytes(lane))
    }

    /// The node of the squeezed lanes `a0..a4` of the state in lane 0.
    #[inline]
    #[target_feature(enable = "neon,sha3")]
    fn squeeze_lane0(a: [uint64x2_t; 5]) -> Node40 {
        let mut out = [0u8; 40];
        let mut i = 0;
        while i < 5 {
            out[8 * i..8 * i + 8].copy_from_slice(&vgetq_lane_u64::<0>(a[i]).to_le_bytes());
            i += 1;
        }
        out
    }

    /// One compression on the two-way kernel, with the same message in both lanes.
    #[target_feature(enable = "neon,sha3")]
    pub(super) fn compress(left: &Node40, right: &Node40) -> Node40 {
        let mut m = [vdupq_n_u64(0); 10];
        let mut i = 0;
        while i < 5 {
            m[i] = dup_lane(left, i);
            m[5 + i] = dup_lane(right, i);
            i += 1;
        }
        squeeze_lane0(full(&m))
    }

    /// [`compress`] of two 32-byte chunks, each padded with eight zero bytes.
    #[target_feature(enable = "neon,sha3")]
    pub(super) fn compress_padded32(left: &[u8; 32], right: &[u8; 32]) -> Node40 {
        let mut m = [vdupq_n_u64(0); 8];
        let mut i = 0;
        while i < 4 {
            m[i] = dup_lane(left, i);
            m[4 + i] = dup_lane(right, i);
            i += 1;
        }
        squeeze_lane0(padded(&m))
    }

    /// Four states, two per vector, interleaved.
    mod x4 {
        use core::arch::aarch64::uint64x2_t;

        /// Lane `j` of `.0` is state `j`, of `.1` state `2 + j`.
        #[derive(Clone, Copy)]
        pub(super) struct Pair(pub(super) uint64x2_t, pub(super) uint64x2_t);

        #[inline]
        #[target_feature(enable = "neon,sha3")]
        fn xor(a: Pair, b: Pair) -> Pair {
            Pair(super::xor(a.0, b.0), super::xor(a.1, b.1))
        }

        #[inline]
        #[target_feature(enable = "neon,sha3")]
        fn xor3(a: Pair, b: Pair, c: Pair) -> Pair {
            Pair(super::xor3(a.0, b.0, c.0), super::xor3(a.1, b.1, c.1))
        }

        #[inline]
        #[target_feature(enable = "neon,sha3")]
        fn xor5(a: Pair, b: Pair, c: Pair, d: Pair, e: Pair) -> Pair {
            Pair(
                super::xor5(a.0, b.0, c.0, d.0, e.0),
                super::xor5(a.1, b.1, c.1, d.1, e.1),
            )
        }

        #[inline]
        #[target_feature(enable = "neon,sha3")]
        fn rax(a: Pair, b: Pair) -> Pair {
            Pair(super::rax(a.0, b.0), super::rax(a.1, b.1))
        }

        #[inline]
        #[target_feature(enable = "neon,sha3")]
        fn xar<const N: i32, const M: i32>(a: Pair, b: Pair) -> Pair {
            Pair(super::xar::<N, M>(a.0, b.0), super::xar::<N, M>(a.1, b.1))
        }

        #[inline]
        #[target_feature(enable = "neon,sha3")]
        fn rot<const N: i32, const M: i32>(a: Pair) -> Pair {
            Pair(super::rot::<N, M>(a.0), super::rot::<N, M>(a.1))
        }

        #[inline]
        #[target_feature(enable = "neon,sha3")]
        fn chi(a: Pair, b: Pair, c: Pair) -> Pair {
            Pair(super::chi(a.0, b.0, c.0), super::chi(a.1, b.1, c.1))
        }

        #[inline]
        #[target_feature(enable = "neon,sha3")]
        fn splat(v: u64) -> Pair {
            Pair(super::splat(v), super::splat(v))
        }

        neon_permutation_40!(
            #[inline]
            #[target_feature(enable = "neon,sha3")]
            pub(super) full,
            padded,
            Pair
        );

        /// `padded` of the vectors of `low` (states 0 and 1) and `high` (states 2 and 3).
        #[inline]
        #[target_feature(enable = "neon,sha3")]
        pub(super) fn padded_x4(
            low: &[uint64x2_t; 8],
            high: &[uint64x2_t; 8],
        ) -> ([uint64x2_t; 5], [uint64x2_t; 5]) {
            let mut m = [splat(0); 8];
            let mut i = 0;
            while i < 8 {
                m[i] = Pair(low[i], high[i]);
                i += 1;
            }
            split(padded(&m))
        }

        /// `full` of the vectors of `low` (states 0 and 1) and `high` (states 2 and 3).
        #[inline]
        #[target_feature(enable = "neon,sha3")]
        pub(super) fn full_x4(
            low: &[uint64x2_t; 10],
            high: &[uint64x2_t; 10],
        ) -> ([uint64x2_t; 5], [uint64x2_t; 5]) {
            let mut m = [splat(0); 10];
            let mut i = 0;
            while i < 10 {
                m[i] = Pair(low[i], high[i]);
                i += 1;
            }
            split(full(&m))
        }

        #[inline(always)]
        fn split(a: [Pair; 5]) -> ([uint64x2_t; 5], [uint64x2_t; 5]) {
            (
                [a[0].0, a[1].0, a[2].0, a[3].0, a[4].0],
                [a[0].1, a[1].1, a[2].1, a[3].1, a[4].1],
            )
        }
    }

    /// Four pairs of nodes at `src` into four nodes at `dst`.
    ///
    /// # Safety
    ///
    /// `src` is valid for reading 8 nodes and `dst` for writing 4; every read happens before the
    /// first write, so they may overlap.
    #[inline]
    #[target_feature(enable = "neon,sha3")]
    pub(super) unsafe fn pairs_x4(src: *const Node40, dst: *mut Node40) {
        let low = load_pairs(src);
        let high = load_pairs(src.add(4));
        let (a, b) = x4::full_x4(&low, &high);
        store_nodes(dst, a);
        store_nodes(dst.add(2), b);
    }

    /// Four pairs of 32-byte chunks at `chunks` into four nodes at `dst`.
    ///
    /// # Safety
    ///
    /// `chunks` is valid for reading 8 chunks and `dst` for writing 4 nodes.
    #[inline]
    #[target_feature(enable = "neon,sha3")]
    pub(super) unsafe fn padded32_x4(chunks: *const [u8; 32], dst: *mut Node40) {
        let low = load_padded32_pairs(chunks);
        let high = load_padded32_pairs(chunks.add(4));
        let (a, b) = x4::padded_x4(&low, &high);
        store_nodes(dst, a);
        store_nodes(dst.add(2), b);
    }

    level_functions!(
        "neon,sha3",
        (4, pairs_x4, padded32_x4),
        (2, pairs_x2, padded32_x2)
    );
}

/// Two states per vector, and a third in general-purpose registers, on NEON alone.
mod plain {
    use super::*;

    #[inline]
    #[target_feature(enable = "neon")]
    fn xor(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        veorq_u64(a, b)
    }

    #[inline]
    #[target_feature(enable = "neon")]
    fn xor3(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
        veorq_u64(veorq_u64(a, b), c)
    }

    #[inline]
    #[target_feature(enable = "neon")]
    fn xor5(
        a: uint64x2_t,
        b: uint64x2_t,
        c: uint64x2_t,
        d: uint64x2_t,
        e: uint64x2_t,
    ) -> uint64x2_t {
        veorq_u64(veorq_u64(veorq_u64(a, b), veorq_u64(c, d)), e)
    }

    /// `rotl(a, N)`, with `M = 64 - N`: the shift left, and the shift right inserted under it.
    #[inline]
    #[target_feature(enable = "neon")]
    fn rot<const N: i32, const M: i32>(a: uint64x2_t) -> uint64x2_t {
        const { assert!(N + M == 64) };
        vsriq_n_u64::<M>(vshlq_n_u64::<N>(a), a)
    }

    /// `a ^ rotl(b, 1)`.
    #[inline]
    #[target_feature(enable = "neon")]
    fn rax(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        veorq_u64(a, rot::<1, 63>(b))
    }

    /// `rotl(a ^ b, N)`, with `M = 64 - N`.
    #[inline]
    #[target_feature(enable = "neon")]
    fn xar<const N: i32, const M: i32>(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        rot::<N, M>(veorq_u64(a, b))
    }

    /// `a ^ (!b & c)`.
    #[inline]
    #[target_feature(enable = "neon")]
    fn chi(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
        veorq_u64(a, vbicq_u64(c, b))
    }

    #[inline]
    #[target_feature(enable = "neon")]
    fn splat(v: u64) -> uint64x2_t {
        vdupq_n_u64(v)
    }

    neon_permutation_40!(
        #[inline]
        #[target_feature(enable = "neon")]
        full,
        padded,
        uint64x2_t
    );

    /// Two pairs of nodes at `src` into two nodes at `dst`.
    ///
    /// # Safety
    ///
    /// As for [`super::sha3::pairs_x2`].
    #[inline]
    #[target_feature(enable = "neon")]
    pub(super) unsafe fn pairs_x2(src: *const Node40, dst: *mut Node40) {
        let m = load_pairs(src);
        store_nodes(dst, full(&m));
    }

    /// Two pairs of 32-byte chunks at `chunks` into two nodes at `dst`.
    ///
    /// # Safety
    ///
    /// As for [`super::sha3::padded32_x2`].
    #[inline]
    #[target_feature(enable = "neon")]
    pub(super) unsafe fn padded32_x2(chunks: *const [u8; 32], dst: *mut Node40) {
        let m = load_padded32_pairs(chunks);
        store_nodes(dst, padded(&m));
    }

    /// Three states: two in a vector, and one in 64-bit general-purpose registers, so the
    /// integer units hash a third pair while the vector units, slower here than with the SHA-3
    /// instructions, hash two.
    mod x3 {
        use core::arch::aarch64::*;

        /// States 0 and 1 in `.0`, state 2 in `.1`.
        #[derive(Clone, Copy)]
        pub(super) struct Hybrid(pub(super) uint64x2_t, pub(super) u64);

        #[inline]
        #[target_feature(enable = "neon")]
        fn xor(a: Hybrid, b: Hybrid) -> Hybrid {
            Hybrid(super::xor(a.0, b.0), a.1 ^ b.1)
        }

        #[inline]
        #[target_feature(enable = "neon")]
        fn xor3(a: Hybrid, b: Hybrid, c: Hybrid) -> Hybrid {
            Hybrid(super::xor3(a.0, b.0, c.0), a.1 ^ b.1 ^ c.1)
        }

        #[inline]
        #[target_feature(enable = "neon")]
        fn xor5(a: Hybrid, b: Hybrid, c: Hybrid, d: Hybrid, e: Hybrid) -> Hybrid {
            Hybrid(
                super::xor5(a.0, b.0, c.0, d.0, e.0),
                a.1 ^ b.1 ^ c.1 ^ d.1 ^ e.1,
            )
        }

        #[inline]
        #[target_feature(enable = "neon")]
        fn rax(a: Hybrid, b: Hybrid) -> Hybrid {
            Hybrid(super::rax(a.0, b.0), a.1 ^ b.1.rotate_left(1))
        }

        #[inline]
        #[target_feature(enable = "neon")]
        fn xar<const N: i32, const M: i32>(a: Hybrid, b: Hybrid) -> Hybrid {
            Hybrid(
                super::xar::<N, M>(a.0, b.0),
                (a.1 ^ b.1).rotate_left(N as u32),
            )
        }

        #[inline]
        #[target_feature(enable = "neon")]
        fn rot<const N: i32, const M: i32>(a: Hybrid) -> Hybrid {
            Hybrid(super::rot::<N, M>(a.0), a.1.rotate_left(N as u32))
        }

        #[inline]
        #[target_feature(enable = "neon")]
        fn chi(a: Hybrid, b: Hybrid, c: Hybrid) -> Hybrid {
            Hybrid(super::chi(a.0, b.0, c.0), a.1 ^ (!b.1 & c.1))
        }

        #[inline]
        #[target_feature(enable = "neon")]
        fn splat(v: u64) -> Hybrid {
            Hybrid(super::splat(v), v)
        }

        neon_permutation_40!(
            #[inline]
            #[target_feature(enable = "neon")]
            pub(super) full,
            padded,
            Hybrid
        );

        /// `full` of the vectors `v` (states 0 and 1) and the lanes `w` (state 2).
        #[inline]
        #[target_feature(enable = "neon")]
        pub(super) fn full_x3(v: &[uint64x2_t; 10], w: &[u64; 10]) -> ([uint64x2_t; 5], [u64; 5]) {
            let mut m = [splat(0); 10];
            let mut i = 0;
            while i < 10 {
                m[i] = Hybrid(v[i], w[i]);
                i += 1;
            }
            split(full(&m))
        }

        /// `padded` of the vectors `v` (states 0 and 1) and the lanes `w` (state 2).
        #[inline]
        #[target_feature(enable = "neon")]
        pub(super) fn padded_x3(v: &[uint64x2_t; 8], w: &[u64; 8]) -> ([uint64x2_t; 5], [u64; 5]) {
            let mut m = [splat(0); 8];
            let mut i = 0;
            while i < 8 {
                m[i] = Hybrid(v[i], w[i]);
                i += 1;
            }
            split(padded(&m))
        }

        #[inline(always)]
        fn split(a: [Hybrid; 5]) -> ([uint64x2_t; 5], [u64; 5]) {
            (
                [a[0].0, a[1].0, a[2].0, a[3].0, a[4].0],
                [a[0].1, a[1].1, a[2].1, a[3].1, a[4].1],
            )
        }
    }

    /// Three pairs of nodes at `src` into three nodes at `dst`.
    ///
    /// # Safety
    ///
    /// `src` is valid for reading 6 nodes and `dst` for writing 3; every read happens before the
    /// first write, so they may overlap.
    #[inline]
    #[target_feature(enable = "neon")]
    pub(super) unsafe fn pairs_x3(src: *const Node40, dst: *mut Node40) {
        let v = load_pairs(src);
        let w = scalar_lanes::<10>(src.add(4).cast());
        let (a, b) = x3::full_x3(&v, &w);
        store_nodes(dst, a);
        store_scalar(dst.add(2), b);
    }

    /// Three pairs of 32-byte chunks at `chunks` into three nodes at `dst`.
    ///
    /// # Safety
    ///
    /// `chunks` is valid for reading 6 chunks and `dst` for writing 3 nodes.
    #[inline]
    #[target_feature(enable = "neon")]
    pub(super) unsafe fn padded32_x3(chunks: *const [u8; 32], dst: *mut Node40) {
        let v = load_padded32_pairs(chunks);
        let w = scalar_lanes::<8>(chunks.add(4).cast());
        let (a, b) = x3::padded_x3(&v, &w);
        store_nodes(dst, a);
        store_scalar(dst.add(2), b);
    }

    level_functions!(
        "neon",
        (3, pairs_x3, padded32_x3),
        (2, pairs_x2, padded32_x2)
    );
}

#[cfg(all(test, feature = "eip8526"))]
pub(crate) mod tests {
    use super::*;
    use crate::keccak40::shake256_pair_40;
    use crate::keccak40_fast::tests::{edge_nodes, random_nodes};
    use crate::merkle8526::fast::{tests::check_trees, Layers, Packing};

    /// The kernels this CPU runs, whichever one [`Kernel::detect`] picks.
    pub(crate) fn kernels() -> Vec<Kernel> {
        if sha3_available() {
            vec![Kernel::Sha3, Kernel::Neon]
        } else {
            vec![Kernel::Neon]
        }
    }

    /// The tree hashing of one kernel: levels and leaf pairs on that kernel, and single pairs on
    /// the one-lane SHA-3 kernel or the portable scalar one to match.
    ///
    /// The kernel is private and fixed at construction, so a hasher only exists for a kernel
    /// that [`kernels`] lists, which is what makes its `unsafe` calls sound.
    pub(crate) struct KernelHasher {
        kernel: Kernel,
    }

    impl KernelHasher {
        /// A hasher for every kernel this CPU runs.
        pub(crate) fn all() -> Vec<KernelHasher> {
            kernels()
                .into_iter()
                .map(|kernel| KernelHasher { kernel })
                .collect()
        }

        /// The kernel the hasher runs.
        pub(crate) fn kernel(&self) -> Kernel {
            self.kernel
        }
    }

    impl Layers for KernelHasher {
        fn hash_pair(&self, left: &Node40, right: &Node40) -> Node40 {
            match self.kernel {
                // SAFETY: a hasher only holds `Sha3` when the CPU has the SHA-3 instructions.
                Kernel::Sha3 => unsafe { compress(left, right) },
                Kernel::Neon => keccak40_fast::compress_portable(left, right),
            }
        }

        fn hash_layer(&self, nodes: &[Node40], out: &mut [Node40], zero: &Node40) {
            let out = &mut out[..nodes.len().div_ceil(2)];
            // SAFETY: the kernel runs on this CPU; distinct borrows of the lengths required.
            unsafe {
                layer(
                    self.kernel,
                    nodes.as_ptr(),
                    out.as_mut_ptr(),
                    nodes.len(),
                    zero,
                )
            }
        }

        fn hash_layer_in_place(&self, nodes: &mut [Node40], zero: &Node40) {
            let p = nodes.as_mut_ptr();
            // SAFETY: the kernel runs on this CPU; the level is read from and written to the
            // same nodes.
            unsafe { layer(self.kernel, p, p, nodes.len(), zero) }
        }

        fn hash_leaf_pairs(&self, packing: Packing, bytes: &[u8], out: &mut [Node40]) {
            match packing {
                Packing::Dense => {
                    let (nodes, rest) = bytes.as_chunks::<40>();
                    assert!(rest.is_empty() && nodes.len() == 2 * out.len());
                    self.hash_layer(nodes, out, &[0u8; 40]);
                }
                Packing::Padded32 => {
                    let (chunks, rest) = bytes.as_chunks::<32>();
                    assert!(rest.is_empty() && chunks.len() == 2 * out.len());
                    // SAFETY: the kernel runs on this CPU; `chunks` holds `2 * out.len()`.
                    unsafe {
                        padded32_pairs(self.kernel, chunks.as_ptr(), out.as_mut_ptr(), out.len())
                    }
                }
            }
        }
    }

    /// The level above `nodes` by the reference, one pair at a time.
    fn reference_level(nodes: &[Node40], zero: &Node40) -> Vec<Node40> {
        nodes
            .chunks(2)
            .map(|pair| shake256_pair_40(&pair[0], pair.get(1).unwrap_or(zero)))
            .collect()
    }

    fn inputs() -> Vec<Node40> {
        let mut nodes = edge_nodes();
        nodes.extend(random_nodes(4096 * 2, 51));
        nodes
    }

    #[test]
    fn detect_picks_sha3_when_present() {
        let expected = if sha3_available() {
            Kernel::Sha3
        } else {
            Kernel::Neon
        };
        assert_eq!(Kernel::detect(), Some(expected));
    }

    #[test]
    fn sha3_single_pair_matches_reference() {
        if !sha3_available() {
            return;
        }
        let nodes = inputs();
        for pair in nodes.as_chunks::<2>().0 {
            // SAFETY: the CPU has the SHA-3 instructions.
            let got = unsafe { compress(&pair[0], &pair[1]) };
            assert_eq!(got, shake256_pair_40(&pair[0], &pair[1]));
            let left: [u8; 32] = pair[0][..32].try_into().unwrap();
            let right: [u8; 32] = pair[1][..32].try_into().unwrap();
            let (mut l40, mut r40) = ([0u8; 40], [0u8; 40]);
            l40[..32].copy_from_slice(&left);
            r40[..32].copy_from_slice(&right);
            // SAFETY: as above.
            let got = unsafe { compress_padded32(&left, &right) };
            assert_eq!(got, shake256_pair_40(&l40, &r40));
        }
        for l in edge_nodes() {
            for r in edge_nodes() {
                // SAFETY: as above.
                let got = unsafe { compress(&l, &r) };
                assert_eq!(got, shake256_pair_40(&l, &r));
            }
        }
    }

    #[test]
    fn whole_level_matches_reference() {
        let nodes = inputs();
        let zero = random_nodes(1, 52)[0];
        let expected = reference_level(&nodes, &zero);
        for kernel in kernels() {
            let mut out = vec![[0u8; 40]; expected.len()];
            // SAFETY: the kernel runs on this CPU; the slices have the lengths required.
            unsafe { layer(kernel, nodes.as_ptr(), out.as_mut_ptr(), nodes.len(), &zero) };
            assert_eq!(out, expected, "{kernel:?}");
        }
    }

    #[test]
    fn layer_matches_reference_for_every_length() {
        let nodes = random_nodes(300, 53);
        let zero = random_nodes(1, 54)[0];
        for kernel in kernels() {
            for len in 0..=nodes.len() {
                let expected = reference_level(&nodes[..len], &zero);
                // Copying: a sentinel after the level must survive.
                let mut out = vec![[0xa5u8; 40]; expected.len() + 1];
                // SAFETY: the kernel runs on this CPU; the slices have the lengths required.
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
        let nodes = random_nodes(2 * 300, 55);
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
                // SAFETY: the kernel runs on this CPU; the slices have the lengths required.
                unsafe { padded32_pairs(kernel, chunks.as_ptr(), out.as_mut_ptr(), pairs) };
                assert_eq!(&out[..pairs], &expected[..], "{kernel:?} {pairs}");
                assert_eq!(out[pairs], [0xa5; 40]);
            }
        }
    }

    /// Every tree of `merkle8526::fast`, bounded and progressive, of nodes and of packed bytes,
    /// on each kernel this CPU runs: the plain NEON one is checked even on a CPU with the SHA-3
    /// instructions, where [`Kernel::detect`] never picks it.
    #[test]
    fn every_kernel_builds_the_reference_trees() {
        let hashers = KernelHasher::all();
        assert_eq!(hashers.len(), kernels().len());
        for hasher in hashers {
            assert!(kernels().contains(&hasher.kernel()));
            check_trees(&hasher);
        }
    }
}
