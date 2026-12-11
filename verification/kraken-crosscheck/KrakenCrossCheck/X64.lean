module

public import Kraken.X64.Semantics
public import Libssz.Merkle.Intrinsics
public import KrakenCrossCheck.Lanes

@[expose] public section

/-!
# The x86 instruction models of libssz agree with Kraken's

`Libssz/Merkle/Intrinsics.lean` states by hand what eight intrinsics of `core::arch::x86_64` do.
The proofs about the SHA-NI kernel are about those definitions, so they are trusted.
[Kraken](https://github.com/AeneasVerif/kraken) gives a semantics to x64 assembly, also by hand
but written independently, and tests it against the processor one instruction at a time. This
file proves that the two say the same for the six of our models that are one instruction in
Kraken:

| libssz model | instruction | Kraken's definition |
|---|---|---|
| `_mm_add_epi32` | `paddd` | `BitVec.packedBinOp 32 (· + ·)` |
| `_mm_shuffle_epi32` | `pshufd` | `BitVec.shuffleDwords` |
| `_mm_alignr_epi8` | `palignr` | `BitVec.alignBytes` |
| `_mm_sha256msg1_epu32` | `sha256msg1` | `Sha256.msg1` |
| `_mm_sha256msg2_epu32` | `sha256msg2` | `Sha256.msg2` |
| `_mm_sha256rnds2_epu32` | `sha256rnds2` | `Sha256.rounds2` |

Each one is proven twice. The `*_eq` theorems compare the two definitions as functions, for
every input. The `*_interp` theorems are about Kraken's interpreter: running the instruction on
`xmm` registers writes to the destination the value our model gives for the destination and the
source, in that order (and `xmm0` for `sha256rnds2`), and changes nothing else.

Not covered: `_mm_set_epi32` and `_mm_extract_epi32` are not one instruction in Kraken (it has
no `pinsrd` or `pextrd`), and which instruction the compiler emits for each intrinsic is still
taken from `stdarch`.
-/

namespace Libssz.KrakenCrossCheck
open Libssz.Merkle

/-! ## The bridge between the two representations

Our models keep an `__m128i` as four `UInt32` lanes, Kraken as a `BitVec 128`. Lane 0 is the
least significant 32 bits in both. -/

/-- The 128 bits of an `__m128i` model: lane 3 on top, lane 0 at the bottom. -/
def toBV (v : M128) : BitVec 128 :=
  v[3].toBitVec ++ v[2].toBitVec ++ v[1].toBitVec ++ v[0].toBitVec

/-- The four lanes of 128 bits. -/
def ofBV (x : BitVec 128) : M128 :=
  #v[.ofBitVec (x.lane 32 0), .ofBitVec (x.lane 32 1), .ofBitVec (x.lane 32 2),
    .ofBitVec (x.lane 32 3)]

theorem getLsbD_toBV (v : M128) (j : Nat) (hj : j < 128) :
    (toBV v).getLsbD j = (v[j / 32]'(by omega)).toBitVec.getLsbD (j % 32) := by
  simp only [toBV, BitVec.getLsbD_append]
  have : j / 32 = 0 ∨ j / 32 = 1 ∨ j / 32 = 2 ∨ j / 32 = 3 := by omega
  rcases this with h | h | h | h <;> simp only [h] <;> grind

/-- Kraken's lane `l` of `toBV v` is lane `l` of `v`. -/
theorem lane32_toBV (v : M128) (l : Nat) (hl : l < 4) : (toBV v).lane 32 l = v[l].toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have h1 : (32 * l + k) / 32 = l := by omega
  have h2 : (32 * l + k) % 32 = k := by omega
  rw [BitVec.lane, BitVec.getLsbD_extractLsb', getLsbD_toBV _ _ (by omega)]
  simp [h1, h2, hk]

/-- `toBV` and `ofBV` are inverse to each other, so the bridge loses nothing. -/
theorem toBV_ofBV (x : BitVec 128) : toBV (ofBV x) = x := by
  apply ext_lanes32; intro l hl
  rw [lane32_toBV _ _ hl]
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [ofBV]

theorem ofBV_toBV (v : M128) : ofBV (toBV v) = v := by
  apply Vector.ext; intro i hi
  apply UInt32.toBitVec_inj.mp
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [ofBV, lane32_toBV]

/-- Kraken's byte `i` of `toBV v` is our byte `i` of `v`. -/
theorem lane8_toBV (v : M128) (i : Nat) (hi : i < 16) :
    (toBV v).lane 8 i = (Intrinsics.byte v i).toBitVec := by
  rw [lane8_eq_lane32 _ _ hi, lane32_toBV _ _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  have h : i / 4 % 4 = i / 4 := by omega
  simp [Intrinsics.byte, h, Nat.shiftRight_eq_div_pow]

theorem lane8_toBV_fromBytes (f : Nat → UInt8) (i : Nat) (hi : i < 16) :
    (toBV (Intrinsics.fromBytes f)).lane 8 i = (f i).toBitVec := by
  rw [lane8_eq_lane32 _ _ hi, lane32_toBV _ _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  have hb : ∀ n, (f n).toNat < 256 := fun n => (f n).toNat_lt
  have := hb 0; have := hb 1; have := hb 2; have := hb 3
  have := hb 4; have := hb 5; have := hb 6; have := hb 7
  have := hb 8; have := hb 9; have := hb 10; have := hb 11
  have := hb 12; have := hb 13; have := hb 14; have := hb 15
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
      i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
    simp [Intrinsics.fromBytes, Nat.shiftRight_eq_div_pow] <;> omega

/-! ## The two definitions of each instruction are the same function -/

/-- `paddd`. -/
theorem add_epi32_eq (a b : M128) :
    toBV (_mm_add_epi32 a b) = BitVec.packedBinOp 32 (· + ·) (toBV a) (toBV b) := by
  apply ext_lanes32; intro l hl
  rw [lane32_toBV _ _ hl, lane_packedBinOp (by decide) _ _ _ _ (by omega), lane32_toBV _ _ hl,
    lane32_toBV _ _ hl]
  simp [_mm_add_epi32]

/-- `pshufd`, for every 8-bit immediate. -/
theorem shuffle_epi32_eq (imm : BitVec 8) (a : M128) :
    toBV (_mm_shuffle_epi32 imm.toNat a) = (toBV a).shuffleDwords imm := by
  apply ext_lanes32; intro l hl
  rw [lane32_toBV _ _ hl, BitVec.shuffleDwords, lane32_ofLanes _ _ hl]
  have h4 : l / 4 = 0 := by omega
  have hm : l % 4 = l := by omega
  rw [h4, hm, lane32_toBV _ _ (by omega)]
  simp [_mm_shuffle_epi32, Nat.shiftRight_eq_div_pow]

/-- `palignr`, for every 8-bit immediate: `a` is the high half and `b` the low one. -/
theorem alignr_epi8_eq (imm : BitVec 8) (a b : M128) :
    toBV (_mm_alignr_epi8 imm.toNat a b) = (toBV a).alignBytes (toBV b) imm := by
  apply ext_lanes8; intro i hi
  rw [_mm_alignr_epi8, lane8_toBV_fromBytes _ _ hi, BitVec.alignBytes, lane8_ofLanes _ _ hi]
  have h1 : i % 16 = i := by omega
  have h2 : i / 16 = 0 := by omega
  simp only [h1, h2, Nat.mul_zero, Nat.zero_add]
  split
  · rename_i h; rw [lane8_toBV _ _ h]
  · split
    · rw [lane8_toBV _ _ (by omega)]
    · rfl

/-! The six functions of FIPS 180-4 that the SHA instructions are made of. -/

open Intrinsics in
theorem smallSigma0_eq (x : UInt32) : (smallSigma0 x).toBitVec = Sha256.σ₀ x.toBitVec := by
  simp [smallSigma0, rotr, Sha256.σ₀, BitVec.rotateRight, BitVec.rotateRightAux]

open Intrinsics in
theorem smallSigma1_eq (x : UInt32) : (smallSigma1 x).toBitVec = Sha256.σ₁ x.toBitVec := by
  simp [smallSigma1, rotr, Sha256.σ₁, BitVec.rotateRight, BitVec.rotateRightAux]

open Intrinsics in
theorem bigSigma0_eq (x : UInt32) : (bigSigma0 x).toBitVec = Sha256.«Σ₀» x.toBitVec := by
  simp [bigSigma0, rotr, Sha256.«Σ₀», BitVec.rotateRight, BitVec.rotateRightAux]

open Intrinsics in
theorem bigSigma1_eq (x : UInt32) : (bigSigma1 x).toBitVec = Sha256.«Σ₁» x.toBitVec := by
  simp [bigSigma1, rotr, Sha256.«Σ₁», BitVec.rotateRight, BitVec.rotateRightAux]

open Intrinsics in
theorem choose_eq (x y z : UInt32) :
    (choose x y z).toBitVec = Sha256.ch x.toBitVec y.toBitVec z.toBitVec := by
  simp [choose, Sha256.ch]

open Intrinsics in
theorem majority_eq (x y z : UInt32) :
    (majority x y z).toBitVec = Sha256.maj x.toBitVec y.toBitVec z.toBitVec := by
  simp [majority, Sha256.maj]

/-- `sha256msg1`. -/
theorem sha256msg1_eq (a b : M128) :
    toBV (_mm_sha256msg1_epu32 a b) = Sha256.msg1 (toBV a) (toBV b) := by
  apply ext_lanes32; intro l hl
  rw [lane32_toBV _ _ hl, Sha256.msg1, lane32_ofLanes _ _ hl]
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [_mm_sha256msg1_epu32, lane32_toBV, smallSigma0_eq]

/-- `sha256msg2`. -/
theorem sha256msg2_eq (a b : M128) :
    toBV (_mm_sha256msg2_epu32 a b) = Sha256.msg2 (toBV a) (toBV b) := by
  apply ext_lanes32; intro l hl
  rw [lane32_toBV _ _ hl, Sha256.msg2]
  simp only [lane32_ofLanes _ _ hl]
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [_mm_sha256msg2_epu32, lane32_toBV, smallSigma1_eq]

/-- `sha256rnds2`: two rounds, with the state split as CDGH and ABEF. -/
theorem sha256rnds2_eq (cdgh abef wk : M128) :
    toBV (_mm_sha256rnds2_epu32 cdgh abef wk) =
      Sha256.rounds2 (toBV cdgh) (toBV abef) (toBV wk) := by
  apply ext_lanes32; intro l hl
  rw [lane32_toBV _ _ hl, Sha256.rounds2]
  simp only [lane32_ofLanes _ _ hl]
  match l, hl with
  | 0, _ | 1, _ =>
    simp [_mm_sha256rnds2_epu32, Sha256.State.round, lane32_toBV, bigSigma1_eq, choose_eq]
  | 2, _ | 3, _ =>
    simp [_mm_sha256rnds2_epu32, Sha256.State.round, lane32_toBV, bigSigma0_eq, bigSigma1_eq,
      choose_eq, majority_eq]

/-! ## The instructions, in Kraken's interpreter

`AvxOperation.interp i p s next` runs instruction `i` on the machine state `s` and passes the
new state to `next`. `d` and `r` are any two `xmm` registers, `d` the destination. `x s r` reads
the register as one of our models; `MachineData.setAvxLegacyReg` writes the low 128 bits of a
register and keeps the rest of it, as the SSE encodings do. -/

section Interp
variable [AddressSize]

/-- The `xmm` register `r` of the state, as an `__m128i` model. -/
abbrev x (s : MachineData) (r : RegMm) : M128 := ofBV (s.zmms.get (.xmm r))

/-- `paddd %r, %d` computes `_mm_add_epi32(d, r)`. -/
theorem paddd_interp (d r : RegMm) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) :
    (AvxOperation.paddd (.avx (.xmm d)) (.avx (.xmm r))).interp p s next =
      next (s.setAvxLegacyReg (.xmm d) (toBV (_mm_add_epi32 (x s d) (x s r)))) := by
  simp [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy, add_epi32_eq,
    toBV_ofBV]

/-- `pshufd $imm, %r, %d` computes `_mm_shuffle_epi32::<imm>(r)`. -/
theorem pshufd_interp (d r : RegMm) (imm : Int64) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) :
    (AvxOperation.pshufd (.avx (.xmm d)) (.avx (.xmm r)) (.int64 imm)).interp p s next =
      next (s.setAvxLegacyReg (.xmm d)
        (toBV (_mm_shuffle_epi32 (imm.toBitVec.take 8).toNat (x s r)))) := by
  simp [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy, ConstExpr.interp,
    shuffle_epi32_eq, toBV_ofBV]

/-- `palignr $imm, %r, %d` computes `_mm_alignr_epi8::<imm>(d, r)`. -/
theorem palignr_interp (d r : RegMm) (imm : Int64) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) :
    (AvxOperation.palignr (.avx (.xmm d)) (.avx (.xmm r)) (.int64 imm)).interp p s next =
      next (s.setAvxLegacyReg (.xmm d)
        (toBV (_mm_alignr_epi8 (imm.toBitVec.take 8).toNat (x s d) (x s r)))) := by
  simp [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy, ConstExpr.interp,
    alignr_epi8_eq, toBV_ofBV]

/-- `sha256msg1 %r, %d` computes `_mm_sha256msg1_epu32(d, r)`. -/
theorem sha256msg1_interp (d r : RegMm) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) :
    (AvxOperation.sha256msg1 (.avx (.xmm d)) (.avx (.xmm r))).interp p s next =
      next (s.setAvxLegacyReg (.xmm d) (toBV (_mm_sha256msg1_epu32 (x s d) (x s r)))) := by
  simp [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy, sha256msg1_eq,
    toBV_ofBV]

/-- `sha256msg2 %r, %d` computes `_mm_sha256msg2_epu32(d, r)`. -/
theorem sha256msg2_interp (d r : RegMm) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) :
    (AvxOperation.sha256msg2 (.avx (.xmm d)) (.avx (.xmm r))).interp p s next =
      next (s.setAvxLegacyReg (.xmm d) (toBV (_mm_sha256msg2_epu32 (x s d) (x s r)))) := by
  simp [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy, sha256msg2_eq,
    toBV_ofBV]

/-- `sha256rnds2 %r, %d` computes `_mm_sha256rnds2_epu32(d, r, xmm0)`. -/
theorem sha256rnds2_interp (d r : RegMm) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) :
    (AvxOperation.sha256rnds2 (.avx (.xmm d)) (.avx (.xmm r))).interp p s next =
      next (s.setAvxLegacyReg (.xmm d)
        (toBV (_mm_sha256rnds2_epu32 (x s d) (x s r) (x s .mm0)))) := by
  simp [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy, sha256rnds2_eq,
    toBV_ofBV]

end Interp

end Libssz.KrakenCrossCheck
