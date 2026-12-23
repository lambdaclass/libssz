module
public import Libssz.Merkle.Intrinsics
@[expose] public section

/-!
# Hand-written models of the AVX2 and AVX-512 instructions of the wide kernels

`crates/ssz-merkle/src/avx2.rs` and `avx512.rs` hash eight and sixteen pairs of nodes at a
time. This file states what we **assume** each intrinsic they use does, and what the two
memory accesses of `x86.rs` do. Like `Intrinsics.lean`, it is part of the trusted computing
base.

An `__m256i` is eight 32-bit lanes and an `__m512i` is sixteen. Lane `l` is bits `32·l` to
`32·l + 31`. Almost every instruction is the same on both widths, so it is defined once, in the
namespace `Wide`, on `n` lanes. Those that Intel defines inside each 128-bit block (the
`unpack`s and `shuffle_epi8`) are defined here inside each block of four lanes.

Sources: the Intel® Intrinsics Guide and the Intel manual (SDM vol. 2, the sections on `VPADDD`,
`VPAND`, `VPOR`, `VPXOR`, `VPSRLD`, `VPSLLD`, `VPRORD`, `VPTERNLOGD`, `VPUNPCKLDQ`, `VPUNPCKHDQ`,
`VPUNPCKLQDQ`, `VPUNPCKHQDQ`, `VPSHUFB`, `VPBROADCASTD`, `VBROADCASTI128`, `VBROADCASTI32X4`,
`VINSERTI128`, `VINSERTI32X4`, `VEXTRACTI128`, `VEXTRACTI32X4`, `MOVDQU`), and Rust's `stdarch`
(`core_arch/src/x86/{sse2,avx,avx2,avx512f,avx512bw}.rs`).

The immediate arguments (`imm`) model the valid range of Rust's const generic: 0 to 255, 0 to 3
for the 128-bit blocks of an `__m512i`, and 0 or 1 for those of an `__m256i`.
-/

namespace Libssz.Merkle

/-- `__m256i`: lane `l` holds bits `32·l` to `32·l + 31`. -/
abbrev M256 := Vector UInt32 8

/-- `__m512i`: lane `l` holds bits `32·l` to `32·l + 31`. -/
abbrev M512 := Vector UInt32 16

namespace Wide

variable {n : Nat}

/-- Lane `i`. The definitions below only ask for lanes below `n`. -/
def lane (a : Vector UInt32 n) (i : Nat) : UInt32 := a[i]?.getD 0

/-- Lane-wise addition, modulo 2³². -/
def add (a b : Vector UInt32 n) : Vector UInt32 n := .ofFn fun l => a[l] + b[l]
/-- Lane-wise subtraction, modulo 2³². -/
def sub (a b : Vector UInt32 n) : Vector UInt32 n := .ofFn fun l => a[l] - b[l]
/-- Bitwise and. -/
def and (a b : Vector UInt32 n) : Vector UInt32 n := .ofFn fun l => a[l] &&& b[l]
/-- Bitwise or. -/
def or (a b : Vector UInt32 n) : Vector UInt32 n := .ofFn fun l => a[l] ||| b[l]
/-- Bitwise exclusive or. -/
def xor (a b : Vector UInt32 n) : Vector UInt32 n := .ofFn fun l => a[l] ^^^ b[l]

/-- Each lane shifted right, filling with zeros. A count over 31 gives 0. -/
def srli (imm : Nat) (a : Vector UInt32 n) : Vector UInt32 n := .ofFn fun l =>
  if imm < 32 then a[l] >>> UInt32.ofNat imm else 0

/-- Each lane shifted left, filling with zeros. A count over 31 gives 0. -/
def slli (imm : Nat) (a : Vector UInt32 n) : Vector UInt32 n := .ofFn fun l =>
  if imm < 32 then a[l] <<< UInt32.ofNat imm else 0

/-- Each lane rotated right, by the count modulo 32. -/
def ror (imm : Nat) (a : Vector UInt32 n) : Vector UInt32 n := .ofFn fun l =>
  if imm % 32 = 0 then a[l] else Intrinsics.rotr a[l] (UInt32.ofNat (imm % 32))

/-- `x` where the bit is wanted set, its complement where it is wanted clear. -/
def literal (wanted : Bool) (x : UInt32) : UInt32 := if wanted then x else ~~~x

/-- The boolean function of three bits whose truth table is `imm`: the result is bit
`4·a + 2·b + c` of `imm`. It is written as the `or` of the rows of the table that give 1. -/
def ternaryWord (imm : Nat) (a b c : UInt32) : UInt32 :=
  let row (j : Nat) : UInt32 :=
    if imm.testBit j then
      literal (j.testBit 2) a &&& literal (j.testBit 1) b &&& literal (j.testBit 0) c
    else 0
  row 0 ||| row 1 ||| row 2 ||| row 3 ||| row 4 ||| row 5 ||| row 6 ||| row 7

/-- `ternaryWord` in every lane. -/
def ternary (imm : Nat) (a b c : Vector UInt32 n) : Vector UInt32 n := .ofFn fun l =>
  ternaryWord imm a[l] b[l] c[l]

/-- The two low lanes of each block of `a` and `b`, interleaved. -/
def unpackLo32 (a b : Vector UInt32 n) : Vector UInt32 n := .ofFn fun l =>
  let i := l.val / 4 * 4 + l.val % 4 / 2
  if l.val % 2 = 0 then lane a i else lane b i

/-- The two high lanes of each block of `a` and `b`, interleaved. -/
def unpackHi32 (a b : Vector UInt32 n) : Vector UInt32 n := .ofFn fun l =>
  let i := l.val / 4 * 4 + 2 + l.val % 4 / 2
  if l.val % 2 = 0 then lane a i else lane b i

/-- The low 64 bits of each block of `a`, then those of `b`. -/
def unpackLo64 (a b : Vector UInt32 n) : Vector UInt32 n := .ofFn fun l =>
  let i := l.val / 4 * 4 + l.val % 2
  if l.val % 4 < 2 then lane a i else lane b i

/-- The high 64 bits of each block of `a`, then those of `b`. -/
def unpackHi64 (a b : Vector UInt32 n) : Vector UInt32 n := .ofFn fun l =>
  let i := l.val / 4 * 4 + 2 + l.val % 2
  if l.val % 4 < 2 then lane a i else lane b i

/-- Byte `i` of the vector (byte 0 is the least significant). -/
def byte (a : Vector UInt32 n) (i : Nat) : UInt8 :=
  UInt8.ofNat ((lane a (i / 4)).toNat / 2 ^ (8 * (i % 4)))

/-- `VPSHUFB`: byte `i` is 0 if the top bit of byte `i` of `order` is set; otherwise, the byte of
`a`, in the same block of sixteen, that the four low bits select. -/
def shuffleBytes (a order : Vector UInt32 n) : Vector UInt32 n :=
  let out (i : Nat) : Nat :=
    let o := (byte order i).toNat
    if 128 ≤ o then 0 else (byte a (i / 16 * 16 + o % 16)).toNat
  .ofFn fun l => UInt32.ofNat (out (4 * l.val) + 2 ^ 8 * out (4 * l.val + 1) +
    2 ^ 16 * out (4 * l.val + 2) + 2 ^ 24 * out (4 * l.val + 3))

/-- The same 32-bit integer in every lane. -/
def splat (x : Int32) : Vector UInt32 n := .replicate n x.toUInt32

/-- The same 128 bits in every block. -/
def broadcast128 (a : M128) : Vector UInt32 n := .ofFn fun l => lane a (l.val % 4)

/-- Block `q` of `a`. -/
def block (a : Vector UInt32 n) (q : Nat) : M128 := .ofFn fun l => lane a (4 * q + l.val)

end Wide

/-! ## AVX2 -/

/-- `_mm256_add_epi32(a, b)` (`VPADDD`). -/
def _mm256_add_epi32 (a b : M256) : M256 := Wide.add a b
/-- `_mm256_and_si256(a, b)` (`VPAND`). -/
def _mm256_and_si256 (a b : M256) : M256 := Wide.and a b
/-- `_mm256_or_si256(a, b)` (`VPOR`). -/
def _mm256_or_si256 (a b : M256) : M256 := Wide.or a b
/-- `_mm256_xor_si256(a, b)` (`VPXOR`). -/
def _mm256_xor_si256 (a b : M256) : M256 := Wide.xor a b
/-- `_mm256_srli_epi32::<imm>(a)` (`VPSRLD`). -/
def _mm256_srli_epi32 (imm : Nat) (a : M256) : M256 := Wide.srli imm a
/-- `_mm256_slli_epi32::<imm>(a)` (`VPSLLD`). -/
def _mm256_slli_epi32 (imm : Nat) (a : M256) : M256 := Wide.slli imm a
/-- `_mm256_unpacklo_epi32(a, b)` (`VPUNPCKLDQ`). -/
def _mm256_unpacklo_epi32 (a b : M256) : M256 := Wide.unpackLo32 a b
/-- `_mm256_unpackhi_epi32(a, b)` (`VPUNPCKHDQ`). -/
def _mm256_unpackhi_epi32 (a b : M256) : M256 := Wide.unpackHi32 a b
/-- `_mm256_unpacklo_epi64(a, b)` (`VPUNPCKLQDQ`). -/
def _mm256_unpacklo_epi64 (a b : M256) : M256 := Wide.unpackLo64 a b
/-- `_mm256_unpackhi_epi64(a, b)` (`VPUNPCKHQDQ`). -/
def _mm256_unpackhi_epi64 (a b : M256) : M256 := Wide.unpackHi64 a b
/-- `_mm256_shuffle_epi8(a, order)` (`VPSHUFB`). -/
def _mm256_shuffle_epi8 (a order : M256) : M256 := Wide.shuffleBytes a order
/-- `_mm256_set1_epi32(x)` (`VPBROADCASTD`). -/
def _mm256_set1_epi32 (x : Int32) : M256 := Wide.splat x
/-- `_mm256_broadcastsi128_si256(a)` (`VBROADCASTI128`). -/
def _mm256_broadcastsi128_si256 (a : M128) : M256 := Wide.broadcast128 a
/-- `_mm256_set_m128i(hi, lo)` (`VINSERTI128`): `lo` in the low 128 bits, `hi` in the high. -/
def _mm256_set_m128i (hi lo : M128) : M256 := .ofFn fun l =>
  if l.val < 4 then Wide.lane lo l.val else Wide.lane hi (l.val - 4)
/-- `_mm256_extracti128_si256::<imm>(a)` (`VEXTRACTI128`): block `imm`. -/
def _mm256_extracti128_si256 (imm : Nat) (a : M256) : M128 := Wide.block a (imm % 2)

/-! ## AVX-512 F and BW -/

/-- `_mm512_add_epi32(a, b)` (`VPADDD`). -/
def _mm512_add_epi32 (a b : M512) : M512 := Wide.add a b
/-- `_mm512_sub_epi32(a, b)` (`VPSUBD`). -/
def _mm512_sub_epi32 (a b : M512) : M512 := Wide.sub a b
/-- `_mm512_srli_epi32::<imm>(a)` (`VPSRLD`). -/
def _mm512_srli_epi32 (imm : Nat) (a : M512) : M512 := Wide.srli imm a
/-- `_mm512_ror_epi32::<imm>(a)` (`VPRORD`). -/
def _mm512_ror_epi32 (imm : Nat) (a : M512) : M512 := Wide.ror imm a
/-- `_mm512_ternarylogic_epi32::<imm>(a, b, c)` (`VPTERNLOGD`). -/
def _mm512_ternarylogic_epi32 (imm : Nat) (a b c : M512) : M512 := Wide.ternary imm a b c
/-- `_mm512_unpacklo_epi32(a, b)` (`VPUNPCKLDQ`). -/
def _mm512_unpacklo_epi32 (a b : M512) : M512 := Wide.unpackLo32 a b
/-- `_mm512_unpackhi_epi32(a, b)` (`VPUNPCKHDQ`). -/
def _mm512_unpackhi_epi32 (a b : M512) : M512 := Wide.unpackHi32 a b
/-- `_mm512_unpacklo_epi64(a, b)` (`VPUNPCKLQDQ`). -/
def _mm512_unpacklo_epi64 (a b : M512) : M512 := Wide.unpackLo64 a b
/-- `_mm512_unpackhi_epi64(a, b)` (`VPUNPCKHQDQ`). -/
def _mm512_unpackhi_epi64 (a b : M512) : M512 := Wide.unpackHi64 a b
/-- `_mm512_shuffle_epi8(a, order)` (`VPSHUFB`). -/
def _mm512_shuffle_epi8 (a order : M512) : M512 := Wide.shuffleBytes a order
/-- `_mm512_set1_epi32(x)` (`VPBROADCASTD`). -/
def _mm512_set1_epi32 (x : Int32) : M512 := Wide.splat x
/-- `_mm512_broadcast_i32x4(a)` (`VBROADCASTI32X4`). -/
def _mm512_broadcast_i32x4 (a : M128) : M512 := Wide.broadcast128 a
/-- `_mm512_zextsi128_si512(a)` (`VMOVDQA`): `a` in the low 128 bits, zeros above. -/
def _mm512_zextsi128_si512 (a : M128) : M512 := .ofFn fun l =>
  if l.val < 4 then Wide.lane a l.val else 0
/-- `_mm512_inserti32x4::<imm>(a, b)` (`VINSERTI32X4`): `a` with block `imm` replaced by `b`. -/
def _mm512_inserti32x4 (imm : Nat) (a : M512) (b : M128) : M512 := .ofFn fun l =>
  if l.val / 4 = imm % 4 then Wide.lane b (l.val % 4) else a[l]
/-- `_mm512_extracti32x4_epi32::<imm>(a)` (`VEXTRACTI32X4`): block `imm`. -/
def _mm512_extracti32x4_epi32 (imm : Nat) (a : M512) : M128 := Wide.block a (imm % 4)

/-! ## The two memory accesses of `x86.rs` -/

/-- `load_bytes` (`MOVDQU` from memory): byte `i` of the vector is byte `i` of the array. -/
def load_bytes (bytes : Nat → UInt8) : M128 := Intrinsics.fromBytes bytes

/-- Byte `i` of what `store_bytes` (`MOVDQU` to memory) leaves in the array: byte `i` of the
vector. -/
def store_bytes (a : M128) (i : Nat) : UInt8 := Intrinsics.byte a i

end Libssz.Merkle
