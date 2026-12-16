//! Pure-Rust scalar `Keccak-f[1600]` 80-byte to 40-byte Merkle parent compressor.
//!
//! Supports both FIPS 202 `SHAKE256-320` (`suffix = 0x1f`) and legacy `Keccak-320`
//! (`suffix = 0x01`) at rate `r = 136` bytes and capacity `c = 64` bytes (512 bits).
//! Because an 80-byte Merkle parent `left || right` fits strictly inside a single
//! 136-byte rate block, hashing two 40-byte nodes requires exactly one `Keccak-f[1600]`
//! permutation and no multi-block sponge buffering.

/// FIPS 202 SHAKE256 domain-separation and padding byte (`1111 || 1`, LSB-first).
pub const SHAKE256_SUFFIX: u8 = 0x1f;

/// Legacy Keccak domain-separation and padding byte (`1`, LSB-first).
pub const KECCAK_LEGACY_SUFFIX: u8 = 0x01;

/// The 24 FIPS 202 §3.2.5 round constants for `Keccak-f[1600]`.
pub const RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

/// 1600-bit `Keccak-f[1600]` state laid out as 25 64-bit lanes (`a_{x + 5y}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct State {
    pub a0: u64,
    pub a1: u64,
    pub a2: u64,
    pub a3: u64,
    pub a4: u64,
    pub a5: u64,
    pub a6: u64,
    pub a7: u64,
    pub a8: u64,
    pub a9: u64,
    pub a10: u64,
    pub a11: u64,
    pub a12: u64,
    pub a13: u64,
    pub a14: u64,
    pub a15: u64,
    pub a16: u64,
    pub a17: u64,
    pub a18: u64,
    pub a19: u64,
    pub a20: u64,
    pub a21: u64,
    pub a22: u64,
    pub a23: u64,
    pub a24: u64,
}

/// Rotate a 64-bit lane left by `n` bits (`1 <= n < 64`).
// Written with shifts, not `rotate_left`: the Lean proofs (`Keccak40.lean`) are about this form,
// as Aeneas extracts it.
#[allow(clippy::manual_rotate)]
#[inline(always)]
fn rotl(v: u64, n: u32) -> u64 {
    (v << n) | (v >> (64 - n))
}

/// FIPS 202 §3.2.1 `theta` step mapping.
#[inline(always)]
pub fn theta(a: State) -> State {
    let c0 = a.a0 ^ a.a5 ^ a.a10 ^ a.a15 ^ a.a20;
    let c1 = a.a1 ^ a.a6 ^ a.a11 ^ a.a16 ^ a.a21;
    let c2 = a.a2 ^ a.a7 ^ a.a12 ^ a.a17 ^ a.a22;
    let c3 = a.a3 ^ a.a8 ^ a.a13 ^ a.a18 ^ a.a23;
    let c4 = a.a4 ^ a.a9 ^ a.a14 ^ a.a19 ^ a.a24;

    let d0 = c4 ^ rotl(c1, 1);
    let d1 = c0 ^ rotl(c2, 1);
    let d2 = c1 ^ rotl(c3, 1);
    let d3 = c2 ^ rotl(c4, 1);
    let d4 = c3 ^ rotl(c0, 1);

    State {
        a0: a.a0 ^ d0,
        a1: a.a1 ^ d1,
        a2: a.a2 ^ d2,
        a3: a.a3 ^ d3,
        a4: a.a4 ^ d4,
        a5: a.a5 ^ d0,
        a6: a.a6 ^ d1,
        a7: a.a7 ^ d2,
        a8: a.a8 ^ d3,
        a9: a.a9 ^ d4,
        a10: a.a10 ^ d0,
        a11: a.a11 ^ d1,
        a12: a.a12 ^ d2,
        a13: a.a13 ^ d3,
        a14: a.a14 ^ d4,
        a15: a.a15 ^ d0,
        a16: a.a16 ^ d1,
        a17: a.a17 ^ d2,
        a18: a.a18 ^ d3,
        a19: a.a19 ^ d4,
        a20: a.a20 ^ d0,
        a21: a.a21 ^ d1,
        a22: a.a22 ^ d2,
        a23: a.a23 ^ d3,
        a24: a.a24 ^ d4,
    }
}

/// FIPS 202 §3.2.2 `rho` step mapping.
#[inline(always)]
pub fn rho(a: State) -> State {
    State {
        a0: a.a0,
        a1: rotl(a.a1, 1),
        a2: rotl(a.a2, 62),
        a3: rotl(a.a3, 28),
        a4: rotl(a.a4, 27),
        a5: rotl(a.a5, 36),
        a6: rotl(a.a6, 44),
        a7: rotl(a.a7, 6),
        a8: rotl(a.a8, 55),
        a9: rotl(a.a9, 20),
        a10: rotl(a.a10, 3),
        a11: rotl(a.a11, 10),
        a12: rotl(a.a12, 43),
        a13: rotl(a.a13, 25),
        a14: rotl(a.a14, 39),
        a15: rotl(a.a15, 41),
        a16: rotl(a.a16, 45),
        a17: rotl(a.a17, 15),
        a18: rotl(a.a18, 21),
        a19: rotl(a.a19, 8),
        a20: rotl(a.a20, 18),
        a21: rotl(a.a21, 2),
        a22: rotl(a.a22, 61),
        a23: rotl(a.a23, 56),
        a24: rotl(a.a24, 14),
    }
}

/// FIPS 202 §3.2.3 `pi` step mapping.
#[inline(always)]
pub fn pi(a: State) -> State {
    State {
        a0: a.a0,
        a1: a.a6,
        a2: a.a12,
        a3: a.a18,
        a4: a.a24,
        a5: a.a3,
        a6: a.a9,
        a7: a.a10,
        a8: a.a16,
        a9: a.a22,
        a10: a.a1,
        a11: a.a7,
        a12: a.a13,
        a13: a.a19,
        a14: a.a20,
        a15: a.a4,
        a16: a.a5,
        a17: a.a11,
        a18: a.a17,
        a19: a.a23,
        a20: a.a2,
        a21: a.a8,
        a22: a.a14,
        a23: a.a15,
        a24: a.a21,
    }
}

/// FIPS 202 §3.2.4 `chi` step mapping.
#[inline(always)]
pub fn chi(a: State) -> State {
    State {
        a0: a.a0 ^ ((!a.a1) & a.a2),
        a1: a.a1 ^ ((!a.a2) & a.a3),
        a2: a.a2 ^ ((!a.a3) & a.a4),
        a3: a.a3 ^ ((!a.a4) & a.a0),
        a4: a.a4 ^ ((!a.a0) & a.a1),
        a5: a.a5 ^ ((!a.a6) & a.a7),
        a6: a.a6 ^ ((!a.a7) & a.a8),
        a7: a.a7 ^ ((!a.a8) & a.a9),
        a8: a.a8 ^ ((!a.a9) & a.a5),
        a9: a.a9 ^ ((!a.a5) & a.a6),
        a10: a.a10 ^ ((!a.a11) & a.a12),
        a11: a.a11 ^ ((!a.a12) & a.a13),
        a12: a.a12 ^ ((!a.a13) & a.a14),
        a13: a.a13 ^ ((!a.a14) & a.a10),
        a14: a.a14 ^ ((!a.a10) & a.a11),
        a15: a.a15 ^ ((!a.a16) & a.a17),
        a16: a.a16 ^ ((!a.a17) & a.a18),
        a17: a.a17 ^ ((!a.a18) & a.a19),
        a18: a.a18 ^ ((!a.a19) & a.a15),
        a19: a.a19 ^ ((!a.a15) & a.a16),
        a20: a.a20 ^ ((!a.a21) & a.a22),
        a21: a.a21 ^ ((!a.a22) & a.a23),
        a22: a.a22 ^ ((!a.a23) & a.a24),
        a23: a.a23 ^ ((!a.a24) & a.a20),
        a24: a.a24 ^ ((!a.a20) & a.a21),
    }
}

/// FIPS 202 §3.2.5 `iota` step mapping.
#[inline(always)]
pub fn iota(rc: u64, a: State) -> State {
    State { a0: a.a0 ^ rc, ..a }
}

/// One FIPS 202 §3.3 round: `iota(chi(pi(rho(theta(a)))), rc)`.
#[inline(always)]
pub fn round(rc: u64, a: State) -> State {
    iota(rc, chi(pi(rho(theta(a)))))
}

/// FIPS 202 §3.4 `Keccak-f[1600]` permutation (24 rounds).
pub fn keccak_f1600(mut a: State) -> State {
    let mut i: usize = 0;
    while i < 24 {
        a = round(RC[i], a);
        i += 1;
    }
    a
}

#[inline(always)]
fn load_lane_40(src: &[u8; 40], offset: usize) -> u64 {
    (src[offset] as u64)
        | ((src[offset + 1] as u64) << 8)
        | ((src[offset + 2] as u64) << 16)
        | ((src[offset + 3] as u64) << 24)
        | ((src[offset + 4] as u64) << 32)
        | ((src[offset + 5] as u64) << 40)
        | ((src[offset + 6] as u64) << 48)
        | ((src[offset + 7] as u64) << 56)
}

#[inline(always)]
fn lane_byte(v: u64, shift: u32) -> u8 {
    (v >> shift) as u8
}

#[inline(always)]
fn squeeze_40(s: State) -> [u8; 40] {
    [
        lane_byte(s.a0, 0),
        lane_byte(s.a0, 8),
        lane_byte(s.a0, 16),
        lane_byte(s.a0, 24),
        lane_byte(s.a0, 32),
        lane_byte(s.a0, 40),
        lane_byte(s.a0, 48),
        lane_byte(s.a0, 56),
        lane_byte(s.a1, 0),
        lane_byte(s.a1, 8),
        lane_byte(s.a1, 16),
        lane_byte(s.a1, 24),
        lane_byte(s.a1, 32),
        lane_byte(s.a1, 40),
        lane_byte(s.a1, 48),
        lane_byte(s.a1, 56),
        lane_byte(s.a2, 0),
        lane_byte(s.a2, 8),
        lane_byte(s.a2, 16),
        lane_byte(s.a2, 24),
        lane_byte(s.a2, 32),
        lane_byte(s.a2, 40),
        lane_byte(s.a2, 48),
        lane_byte(s.a2, 56),
        lane_byte(s.a3, 0),
        lane_byte(s.a3, 8),
        lane_byte(s.a3, 16),
        lane_byte(s.a3, 24),
        lane_byte(s.a3, 32),
        lane_byte(s.a3, 40),
        lane_byte(s.a3, 48),
        lane_byte(s.a3, 56),
        lane_byte(s.a4, 0),
        lane_byte(s.a4, 8),
        lane_byte(s.a4, 16),
        lane_byte(s.a4, 24),
        lane_byte(s.a4, 32),
        lane_byte(s.a4, 40),
        lane_byte(s.a4, 48),
        lane_byte(s.a4, 56),
    ]
}

/// Compress two 40-byte nodes `left || right` into a 40-byte parent digest using
/// single-block `Keccak-f[1600]` at rate 136 bytes with domain/padding byte `suffix`.
pub fn compress_80_to_40(left: &[u8; 40], right: &[u8; 40], suffix: u8) -> [u8; 40] {
    let init = State {
        a0: load_lane_40(left, 0),
        a1: load_lane_40(left, 8),
        a2: load_lane_40(left, 16),
        a3: load_lane_40(left, 24),
        a4: load_lane_40(left, 32),
        a5: load_lane_40(right, 0),
        a6: load_lane_40(right, 8),
        a7: load_lane_40(right, 16),
        a8: load_lane_40(right, 24),
        a9: load_lane_40(right, 32),
        a10: suffix as u64,
        a11: 0,
        a12: 0,
        a13: 0,
        a14: 0,
        a15: 0,
        a16: 0x8000_0000_0000_0000,
        a17: 0,
        a18: 0,
        a19: 0,
        a20: 0,
        a21: 0,
        a22: 0,
        a23: 0,
        a24: 0,
    };
    squeeze_40(keccak_f1600(init))
}

/// FIPS 202 `SHAKE256(left || right, 320)` over two 40-byte Merkle nodes.
pub fn shake256_pair_40(left: &[u8; 40], right: &[u8; 40]) -> [u8; 40] {
    compress_80_to_40(left, right, SHAKE256_SUFFIX)
}

/// Legacy `Keccak-320(left || right)` (512-bit capacity, `0x01` pad) over two 40-byte Merkle nodes.
pub fn keccak_pair_40(left: &[u8; 40], right: &[u8; 40]) -> [u8; 40] {
    compress_80_to_40(left, right, KECCAK_LEGACY_SUFFIX)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex_to_40(s: &str) -> [u8; 40] {
        assert_eq!(s.len(), 80);
        let mut out = [0u8; 40];
        let b = s.as_bytes();
        for i in 0..40 {
            let hi = (b[2 * i] as char).to_digit(16).unwrap() as u8;
            let lo = (b[2 * i + 1] as char).to_digit(16).unwrap() as u8;
            out[i] = (hi << 4) | lo;
        }
        out
    }

    #[test]
    fn shake256_320_zeros80_kat() {
        let z = [0u8; 40];
        let expected = hex_to_40(
            "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399",
        );
        assert_eq!(shake256_pair_40(&z, &z), expected);
    }

    #[test]
    fn shake256_320_seq80_kat() {
        let mut left = [0u8; 40];
        let mut right = [0u8; 40];
        for i in 0..40 {
            left[i] = i as u8;
            right[i] = (i + 40) as u8;
        }
        let expected = hex_to_40(
            "c2a11a26513bc86d6251bb14da1e7dd654e1072daa0bc8f06eadc4e6bf0d5a50ca54790545b0f2f9",
        );
        assert_eq!(shake256_pair_40(&left, &right), expected);
    }

    #[test]
    fn shake256_and_keccak_domain_separated() {
        let z = [0u8; 40];
        assert_ne!(shake256_pair_40(&z, &z), keccak_pair_40(&z, &z));
    }
}
