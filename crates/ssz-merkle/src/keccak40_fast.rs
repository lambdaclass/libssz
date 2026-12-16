//! Fast `Keccak-f[1600]` 80-byte to 40-byte SHAKE256/320 compression, compiled with
//! `eip8526-simd` outside the verification examples (`cfg(eip8526_fast)`, never under
//! `cfg(charon)`).
//!
//! Computes exactly [`crate::keccak40::shake256_pair_40`], the reference, rewritten for speed. The rounds are written once, in [`keccak_permutation_40`], over a lane type and five lane
//! operations, and instantiated here for one `u64` state and in `crate::keccak40_simd` for
//! eight (AVX-512) and four (AVX2) states side by side. `crate::keccak40_neon` regroups the same
//! rounds for two, three and four states on AArch64 NEON.
//!
//! Two rounds are cut down to what the 80-byte message makes of them:
//!
//! - Round 0: the absorbed block is the ten message lanes `a0..a9`, the SHAKE256
//!   domain/padding byte `0x1f` in `a10` and the final padding bit in `a16`; the other thirteen lanes are zero. The column
//!   parities then XOR two or three lanes instead of five, and `theta` leaves every zero lane
//!   equal to its column's `D` without an XOR. When both children are 32-byte chunks padded with
//!   eight zero bytes (the leaves of a `uint128` or `uint256` tree), `a4` and `a9` are zero too.
//! - Round 23: only `a0..a4`, the 40 output bytes, are squeezed. They depend on the five lanes
//!   that `pi` moves into row 0, so `rho`, `chi` and `iota` run on those five only.

#[cfg(all(
    target_arch = "aarch64",
    target_endian = "little",
    target_feature = "neon"
))]
use crate::keccak40_neon::{self as simd, Kernel};
#[cfg(target_arch = "x86_64")]
use crate::keccak40_simd::{self as simd, Kernel};
use crate::merkle8526::fast::Packing;
use crate::merkle8526::Node40;

/// The round-0 lane value of the final padding bit (`a16`, the last bit of the 136-byte block).
pub(crate) const PAD_LANE: u64 = 0x8000_0000_0000_0000;

/// The round-0 lane value of the SHAKE256 domain/padding byte (`a10`).
pub(crate) const DOMAIN_LANE: u64 = crate::keccak40::SHAKE256_SUFFIX as u64;

/// `rho`, `pi`, `chi` and `iota` (with round constant lane `rc`) of the `theta` output `e`,
/// written into the state `s`. Used by [`keccak_permutation_40`].
macro_rules! rho_pi_chi_iota {
    ($s:ident, $e:ident, $rc:expr) => {{
        let b0 = $e[0];
        let b1 = rotl::<44>($e[6]);
        let b2 = rotl::<43>($e[12]);
        let b3 = rotl::<21>($e[18]);
        let b4 = rotl::<14>($e[24]);
        let b5 = rotl::<28>($e[3]);
        let b6 = rotl::<20>($e[9]);
        let b7 = rotl::<3>($e[10]);
        let b8 = rotl::<45>($e[16]);
        let b9 = rotl::<61>($e[22]);
        let b10 = rotl::<1>($e[1]);
        let b11 = rotl::<6>($e[7]);
        let b12 = rotl::<25>($e[13]);
        let b13 = rotl::<8>($e[19]);
        let b14 = rotl::<18>($e[20]);
        let b15 = rotl::<27>($e[4]);
        let b16 = rotl::<36>($e[5]);
        let b17 = rotl::<10>($e[11]);
        let b18 = rotl::<15>($e[17]);
        let b19 = rotl::<56>($e[23]);
        let b20 = rotl::<62>($e[2]);
        let b21 = rotl::<55>($e[8]);
        let b22 = rotl::<39>($e[14]);
        let b23 = rotl::<41>($e[15]);
        let b24 = rotl::<2>($e[21]);
        $s[0] = xor(chi(b0, b1, b2), $rc);
        $s[1] = chi(b1, b2, b3);
        $s[2] = chi(b2, b3, b4);
        $s[3] = chi(b3, b4, b0);
        $s[4] = chi(b4, b0, b1);
        $s[5] = chi(b5, b6, b7);
        $s[6] = chi(b6, b7, b8);
        $s[7] = chi(b7, b8, b9);
        $s[8] = chi(b8, b9, b5);
        $s[9] = chi(b9, b5, b6);
        $s[10] = chi(b10, b11, b12);
        $s[11] = chi(b11, b12, b13);
        $s[12] = chi(b12, b13, b14);
        $s[13] = chi(b13, b14, b10);
        $s[14] = chi(b14, b10, b11);
        $s[15] = chi(b15, b16, b17);
        $s[16] = chi(b16, b17, b18);
        $s[17] = chi(b17, b18, b19);
        $s[18] = chi(b18, b19, b15);
        $s[19] = chi(b19, b15, b16);
        $s[20] = chi(b20, b21, b22);
        $s[21] = chi(b21, b22, b23);
        $s[22] = chi(b22, b23, b24);
        $s[23] = chi(b23, b24, b20);
        $s[24] = chi(b24, b20, b21);
    }};
}

/// `theta`'s `D[x] = C[x - 1] ^ rotl(C[x + 1], 1)` from the column parities `C[0..5]`.
macro_rules! theta_d {
    ($c0:expr, $c1:expr, $c2:expr, $c3:expr, $c4:expr) => {{
        let (c0, c1, c2, c3, c4) = ($c0, $c1, $c2, $c3, $c4);
        (
            xor(c4, rotl::<1>(c1)),
            xor(c0, rotl::<1>(c2)),
            xor(c1, rotl::<1>(c3)),
            xor(c2, rotl::<1>(c4)),
            xor(c3, rotl::<1>(c0)),
        )
    }};
}

/// The full `theta` of the state `s`: every lane XORed with its column's `D`.
macro_rules! theta {
    ($s:ident) => {{
        let (d0, d1, d2, d3, d4) = $crate::keccak40_fast::theta_d!(
            xor5($s[0], $s[5], $s[10], $s[15], $s[20]),
            xor5($s[1], $s[6], $s[11], $s[16], $s[21]),
            xor5($s[2], $s[7], $s[12], $s[17], $s[22]),
            xor5($s[3], $s[8], $s[13], $s[18], $s[23]),
            xor5($s[4], $s[9], $s[14], $s[19], $s[24])
        );
        [
            xor($s[0], d0),
            xor($s[1], d1),
            xor($s[2], d2),
            xor($s[3], d3),
            xor($s[4], d4),
            xor($s[5], d0),
            xor($s[6], d1),
            xor($s[7], d2),
            xor($s[8], d3),
            xor($s[9], d4),
            xor($s[10], d0),
            xor($s[11], d1),
            xor($s[12], d2),
            xor($s[13], d3),
            xor($s[14], d4),
            xor($s[15], d0),
            xor($s[16], d1),
            xor($s[17], d2),
            xor($s[18], d3),
            xor($s[19], d4),
            xor($s[20], d0),
            xor($s[21], d1),
            xor($s[22], d2),
            xor($s[23], d3),
            xor($s[24], d4),
        ]
    }};
}

/// Rounds 1 to 22 of the state `s` after round 0, then round 23 reduced to the lanes `a0..a4`
/// that are squeezed; evaluates to those five lanes. Used by [`keccak_permutation_40`].
macro_rules! rounds_1_to_23 {
    ($s:ident) => {{
        let mut round = 1;
        while round < 23 {
            let e = $crate::keccak40_fast::theta!($s);
            $crate::keccak40_fast::rho_pi_chi_iota!($s, e, splat($crate::keccak40::RC[round]));
            round += 1;
        }
        // Round 23: row 0 after `pi` holds the lanes 0, 6, 12, 18 and 24 after `theta`.
        let (d0, d1, d2, d3, d4) = $crate::keccak40_fast::theta_d!(
            xor5($s[0], $s[5], $s[10], $s[15], $s[20]),
            xor5($s[1], $s[6], $s[11], $s[16], $s[21]),
            xor5($s[2], $s[7], $s[12], $s[17], $s[22]),
            xor5($s[3], $s[8], $s[13], $s[18], $s[23]),
            xor5($s[4], $s[9], $s[14], $s[19], $s[24])
        );
        let b0 = xor($s[0], d0);
        let b1 = rotl::<44>(xor($s[6], d1));
        let b2 = rotl::<43>(xor($s[12], d2));
        let b3 = rotl::<21>(xor($s[18], d3));
        let b4 = rotl::<14>(xor($s[24], d4));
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
/// `xor5(L, L, L, L, L)`, `rotl::<N>(L)` (rotate each 64-bit lane left by `N`, `0 < N < 64`),
/// `chi(a, b, c)` (`a ^ (!b & c)`) and `splat(u64)`. The generated functions are:
///
/// - `$full(m: &[L; 10]) -> [L; 5]`: the 80-byte message `m` (lanes `a0..a9`).
/// - `$padded(m: &[L; 8]) -> [L; 5]`: lanes `a0..a3, a5..a8`, with `a4 = a9 = 0`.
///
/// Both return the squeezed lanes `a0..a4`.
macro_rules! keccak_permutation_40 {
    ($(#[$attr:meta])* $vis:vis $full:ident, $padded:ident, $L:ty) => {
        /// The permutation of the block `m[0..10] ‖ 0x1f ‖ 0 … ‖ 0x80`, squeezed to 40 bytes.
        $(#[$attr])*
        $vis fn $full(m: &[$L; 10]) -> [$L; 5] {
            let suffix = splat($crate::keccak40_fast::DOMAIN_LANE);
            let pad = splat($crate::keccak40_fast::PAD_LANE);
            let (d0, d1, d2, d3, d4) = $crate::keccak40_fast::theta_d!(
                xor3(m[0], m[5], suffix),
                xor3(m[1], m[6], pad),
                xor(m[2], m[7]),
                xor(m[3], m[8]),
                xor(m[4], m[9])
            );
            let e = [
                xor(m[0], d0),
                xor(m[1], d1),
                xor(m[2], d2),
                xor(m[3], d3),
                xor(m[4], d4),
                xor(m[5], d0),
                xor(m[6], d1),
                xor(m[7], d2),
                xor(m[8], d3),
                xor(m[9], d4),
                xor(suffix, d0),
                d1,
                d2,
                d3,
                d4,
                d0,
                xor(pad, d1),
                d2,
                d3,
                d4,
                d0,
                d1,
                d2,
                d3,
                d4,
            ];
            let mut s = e;
            $crate::keccak40_fast::rho_pi_chi_iota!(s, e, splat($crate::keccak40::RC[0]));
            $crate::keccak40_fast::rounds_1_to_23!(s)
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
            let d0 = rotl::<1>(c1);
            let d1 = xor(c0, rotl::<1>(c2));
            let d2 = xor(c1, rotl::<1>(c3));
            let d3 = c2;
            let d4 = xor(c3, rotl::<1>(c0));
            let e = [
                xor(m[0], d0),
                xor(m[1], d1),
                xor(m[2], d2),
                xor(m[3], d3),
                d4,
                xor(m[4], d0),
                xor(m[5], d1),
                xor(m[6], d2),
                xor(m[7], d3),
                d4,
                xor(suffix, d0),
                d1,
                d2,
                d3,
                d4,
                d0,
                xor(pad, d1),
                d2,
                d3,
                d4,
                d0,
                d1,
                d2,
                d3,
                d4,
            ];
            let mut s = e;
            $crate::keccak40_fast::rho_pi_chi_iota!(s, e, splat($crate::keccak40::RC[0]));
            $crate::keccak40_fast::rounds_1_to_23!(s)
        }
    };
}

#[cfg(target_arch = "x86_64")]
pub(crate) use keccak_permutation_40;
pub(crate) use {rho_pi_chi_iota, rounds_1_to_23, theta, theta_d};

/// One `u64` lane per state.
mod lanes {
    #[inline(always)]
    pub(super) fn xor(a: u64, b: u64) -> u64 {
        a ^ b
    }

    #[inline(always)]
    pub(super) fn xor3(a: u64, b: u64, c: u64) -> u64 {
        a ^ b ^ c
    }

    #[inline(always)]
    pub(super) fn xor5(a: u64, b: u64, c: u64, d: u64, e: u64) -> u64 {
        a ^ b ^ c ^ d ^ e
    }

    #[inline(always)]
    pub(super) fn rotl<const N: i32>(a: u64) -> u64 {
        a.rotate_left(N as u32)
    }

    #[inline(always)]
    pub(super) fn chi(a: u64, b: u64, c: u64) -> u64 {
        a ^ (!b & c)
    }

    #[inline(always)]
    pub(super) fn splat(v: u64) -> u64 {
        v
    }
}

/// The portable scalar permutation.
mod portable {
    use super::lanes::*;

    keccak_permutation_40!(#[inline] pub(super) full, padded, u64);
}

/// The scalar permutation compiled with BMI1 (`andn` for `chi`) and BMI2 (`rorx`).
#[cfg(target_arch = "x86_64")]
mod bmi {
    use super::lanes::*;
    use super::{message_lanes, squeeze};
    use crate::merkle8526::Node40;

    keccak_permutation_40!(
        #[inline]
        #[target_feature(enable = "bmi1,bmi2")]
        full,
        padded,
        u64
    );

    /// Whether this CPU runs [`permute`].
    pub(super) fn available() -> bool {
        std::is_x86_feature_detected!("bmi1") && std::is_x86_feature_detected!("bmi2")
    }

    /// [`super::compress`] with BMI1 and BMI2.
    #[target_feature(enable = "bmi1,bmi2")]
    pub(super) fn compress(left: &Node40, right: &Node40) -> Node40 {
        squeeze(&full(&message_lanes(left, right)))
    }

    /// [`super::compress_padded32`] with BMI1 and BMI2.
    #[target_feature(enable = "bmi1,bmi2")]
    pub(super) fn compress_padded32(left: &[u8; 32], right: &[u8; 32]) -> Node40 {
        squeeze(&padded(&padded32_lanes(left, right)))
    }

    use super::padded32_lanes;
}

/// The little-endian 64-bit lane at bytes `at..at + 8` of `node`.
#[inline(always)]
fn lane(node: &[u8], at: usize) -> u64 {
    let mut bytes = [0u8; 8];
    bytes.copy_from_slice(&node[at..at + 8]);
    u64::from_le_bytes(bytes)
}

/// The lanes `a0..a9` of the block `left ‖ right`.
#[inline(always)]
fn message_lanes(left: &Node40, right: &Node40) -> [u64; 10] {
    [
        lane(left, 0),
        lane(left, 8),
        lane(left, 16),
        lane(left, 24),
        lane(left, 32),
        lane(right, 0),
        lane(right, 8),
        lane(right, 16),
        lane(right, 24),
        lane(right, 32),
    ]
}

/// The 40 output bytes of the squeezed lanes `a0..a4`.
#[inline(always)]
fn squeeze(a: &[u64; 5]) -> Node40 {
    let mut out = [0u8; 40];
    for (bytes, lane) in out.as_chunks_mut::<8>().0.iter_mut().zip(a) {
        *bytes = lane.to_le_bytes();
    }
    out
}

/// [`crate::keccak40::shake256_pair_40`]: `left ‖ right` absorbed with the SHAKE256
/// domain/padding byte, permuted, and squeezed to 40 bytes.
#[inline]
pub(crate) fn compress(left: &Node40, right: &Node40) -> Node40 {
    #[cfg(target_arch = "x86_64")]
    if bmi::available() {
        // SAFETY: `available` has just confirmed every CPU feature the function enables.
        return unsafe { bmi::compress(left, right) };
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_endian = "little",
        target_feature = "neon"
    ))]
    if simd::sha3_available() {
        // SAFETY: `sha3_available` has just confirmed the CPU has the SHA-3 instructions.
        return unsafe { simd::compress(left, right) };
    }
    compress_portable(left, right)
}

/// [`compress`] without any CPU feature beyond the target's baseline.
#[inline]
pub(crate) fn compress_portable(left: &Node40, right: &Node40) -> Node40 {
    squeeze(&portable::full(&message_lanes(left, right)))
}

/// [`compress`] of two 32-byte chunks, each padded with eight zero bytes to a 40-byte node.
#[inline]
pub(crate) fn compress_padded32(left: &[u8; 32], right: &[u8; 32]) -> Node40 {
    #[cfg(target_arch = "x86_64")]
    if bmi::available() {
        // SAFETY: `available` has just confirmed every CPU feature the function enables.
        return unsafe { bmi::compress_padded32(left, right) };
    }
    #[cfg(all(
        target_arch = "aarch64",
        target_endian = "little",
        target_feature = "neon"
    ))]
    if simd::sha3_available() {
        // SAFETY: `sha3_available` has just confirmed the CPU has the SHA-3 instructions.
        return unsafe { simd::compress_padded32(left, right) };
    }
    squeeze(&portable::padded(&padded32_lanes(left, right)))
}

/// The lanes `a0..a3, a5..a8` of the block `left ‖ 0^8 ‖ right ‖ 0^8`.
#[inline(always)]
fn padded32_lanes(left: &[u8; 32], right: &[u8; 32]) -> [u64; 8] {
    [
        lane(left, 0),
        lane(left, 8),
        lane(left, 16),
        lane(left, 24),
        lane(right, 0),
        lane(right, 8),
        lane(right, 16),
        lane(right, 24),
    ]
}

/// One level of a Merkle tree: `out[k]` is [`compress`] of `nodes[2 * k]` and the node after
/// it, or of a last node without one and `zero`. That is `nodes.len().div_ceil(2)` nodes; the rest
/// of `out` is left as it was.
///
/// # Panics
///
/// If `out` is shorter than that.
pub(crate) fn hash_layer(nodes: &[Node40], out: &mut [Node40], zero: &Node40) {
    let out = &mut out[..nodes.len().div_ceil(2)];
    // SAFETY: `nodes` holds the `nodes.len()` nodes read and `out` the nodes written; the two
    // are distinct borrows, so they do not overlap.
    unsafe { layer(nodes.as_ptr(), out.as_mut_ptr(), nodes.len(), zero) }
}

/// [`hash_layer`] written over the start of `nodes` itself. The nodes from
/// `nodes.len().div_ceil(2)` on are left as they were.
pub(crate) fn hash_layer_in_place(nodes: &mut [Node40], zero: &Node40) {
    let len = nodes.len();
    let p = nodes.as_mut_ptr();
    // SAFETY: the level is read from and written to the same `len` nodes.
    unsafe { layer(p, p, len, zero) }
}

/// `out[k]` is [`compress`] of the leaf chunks `2 * k` and `2 * k + 1` packed in `bytes` under
/// `packing`, each padded with zeros to 40 bytes.
///
/// # Panics
///
/// If `bytes` is not exactly `out.len()` pairs of whole chunks.
pub(crate) fn hash_leaf_pairs(packing: Packing, bytes: &[u8], out: &mut [Node40]) {
    match packing {
        Packing::Dense => {
            let (nodes, rest) = bytes.as_chunks::<40>();
            assert!(rest.is_empty() && nodes.len() == 2 * out.len());
            hash_layer(nodes, out, &[0u8; 40]);
        }
        Packing::Padded32 => {
            let (chunks, rest) = bytes.as_chunks::<32>();
            assert!(rest.is_empty() && chunks.len() == 2 * out.len());
            #[cfg(any(
                target_arch = "x86_64",
                all(
                    target_arch = "aarch64",
                    target_endian = "little",
                    target_feature = "neon"
                )
            ))]
            if let Some(kernel) = Kernel::detect() {
                // SAFETY: the kernel was detected; `chunks` holds `2 * out.len()` chunks.
                unsafe {
                    simd::padded32_pairs(kernel, chunks.as_ptr(), out.as_mut_ptr(), out.len())
                };
                return;
            }
            for (parent, pair) in out.iter_mut().zip(chunks.as_chunks::<2>().0) {
                *parent = compress_padded32(&pair[0], &pair[1]);
            }
        }
    }
}

/// See [`hash_layer`].
///
/// # Safety
///
/// `src` is valid for reading `len` nodes and `dst` for writing `len.div_ceil(2)`; either
/// `dst == src` or the two do not overlap.
unsafe fn layer(src: *const Node40, dst: *mut Node40, len: usize, zero: &Node40) {
    #[cfg(any(
        target_arch = "x86_64",
        all(
            target_arch = "aarch64",
            target_endian = "little",
            target_feature = "neon"
        )
    ))]
    if let Some(kernel) = Kernel::detect() {
        simd::layer(kernel, src, dst, len, zero);
        return;
    }
    layer_scalar(src, dst, len, zero)
}

/// [`layer`] one pair at a time with the scalar kernel.
///
/// # Safety
///
/// As for [`layer`].
unsafe fn layer_scalar(src: *const Node40, dst: *mut Node40, len: usize, zero: &Node40) {
    // Pair `k` is read before `dst[k]` is written, and `k <= 2 * k`.
    let mut k = 0;
    while 2 * k + 1 < len {
        let (left, right) = (*src.add(2 * k), *src.add(2 * k + 1));
        *dst.add(k) = compress(&left, &right);
        k += 1;
    }
    if len % 2 == 1 {
        let last = *src.add(len - 1);
        *dst.add(k) = compress(&last, zero);
    }
}

#[cfg(all(test, feature = "eip8526"))]
pub(crate) mod tests {
    use super::*;
    use crate::keccak40::shake256_pair_40;
    pub(crate) use crate::test_nodes::random_nodes;

    /// Nodes at the edges of the input space: all zeros, all ones, single bits, and patterns.
    pub(crate) fn edge_nodes() -> Vec<Node40> {
        let mut nodes = vec![[0u8; 40], [0xff; 40], [0x80; 40], [0x01; 40]];
        for bit in [0usize, 7, 63, 64, 255, 256, 319] {
            let mut node = [0u8; 40];
            node[bit / 8] |= 1 << (bit % 8);
            nodes.push(node);
        }
        let mut seq = [0u8; 40];
        for (i, b) in seq.iter_mut().enumerate() {
            *b = i as u8;
        }
        nodes.push(seq);
        nodes
    }

    #[test]
    fn compress_matches_reference() {
        let mut nodes = edge_nodes();
        nodes.extend(random_nodes(4096 * 2, 11));
        for pair in nodes.as_chunks::<2>().0 {
            let expected = shake256_pair_40(&pair[0], &pair[1]);
            assert_eq!(compress(&pair[0], &pair[1]), expected);
            assert_eq!(compress_portable(&pair[0], &pair[1]), expected);
        }
        for l in edge_nodes() {
            for r in edge_nodes() {
                assert_eq!(compress(&l, &r), shake256_pair_40(&l, &r));
            }
        }
    }

    #[test]
    fn scalar_layer_matches_reference_for_every_length() {
        let nodes = random_nodes(40, 13);
        let zero = random_nodes(1, 14)[0];
        for len in 0..=nodes.len() {
            let expected: Vec<Node40> = nodes[..len]
                .chunks(2)
                .map(|p| shake256_pair_40(&p[0], p.get(1).unwrap_or(&zero)))
                .collect();
            let mut out = vec![[0xa5u8; 40]; expected.len() + 1];
            // SAFETY: `nodes` has `len` nodes and `out` room for the level; distinct buffers.
            unsafe { layer_scalar(nodes.as_ptr(), out.as_mut_ptr(), len, &zero) };
            assert_eq!(&out[..expected.len()], &expected[..]);
            assert_eq!(out[expected.len()], [0xa5; 40]);
            let mut level = nodes[..len].to_vec();
            let p = level.as_mut_ptr();
            // SAFETY: the level is read from and written to the same `len` nodes.
            unsafe { layer_scalar(p, p, len, &zero) };
            assert_eq!(&level[..expected.len()], &expected[..]);
            assert_eq!(&level[expected.len()..], &nodes[expected.len()..len]);
        }
    }

    #[test]
    fn compress_padded32_matches_reference() {
        let nodes = random_nodes(2048, 12);
        for pair in nodes.as_chunks::<2>().0 {
            let left: [u8; 32] = pair[0][..32].try_into().unwrap();
            let right: [u8; 32] = pair[1][..32].try_into().unwrap();
            let mut l40 = [0u8; 40];
            let mut r40 = [0u8; 40];
            l40[..32].copy_from_slice(&left);
            r40[..32].copy_from_slice(&right);
            assert_eq!(
                compress_padded32(&left, &right),
                shake256_pair_40(&l40, &r40)
            );
        }
    }
}
