module
public import Libssz.Eip8526.Proofs.KeccakRounds
@[expose] public section

/-!
# The compression: `shake256_pair_40` is EthLib's `combine40`

`combine40 left right` is FIPS 202 `SHAKE256(left ‖ right, 320)`. The 80-byte message is shorter
than the rate of 136 bytes, so the sponge absorbs it in one block: lanes 0 to 9 hold the message,
lane 10 the suffix byte `0x1F`, lane 16 the last padding bit, and the other lanes are zero
(`absorbed80`). One Keccak-f[1600] follows, and the 40 output bytes are bytes 0 to 39 of the
state, with no second permutation (`shake256_80`).

The Rust code builds that state from the bytes of the two nodes (`load_lane_40`), permutes it
(`KeccakRounds.lean`) and writes out its first five lanes (`squeeze_40`). The proof of the theorem
evaluates no SHAKE256: it rewrites both sides to the same `keccakF` of the same state.
-/

open Aeneas Aeneas.Std Result
open libssz_eip8526
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Eip8526.Keccak

/-! ## The Rust side: loading lanes and squeezing bytes -/

theorem lane_byte_eq (v : Std.U64) (s : Std.U32) (h : s.val < 64) :
    keccak40.lane_byte v s = ok (UScalar.cast .U8 (⟨v.bv.ushiftRight s.val⟩ : Std.U64)) := by
  unfold keccak40.lane_byte
  have h' : s.val < UScalarTy.U64.numBits := by simp only [UScalarTy.numBits]; omega
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight, h',
    ↓reduceIte, bind_ok]

/-- The low byte of a lane shifted right by `k < 64`, in both arithmetics. -/
theorem byte_cast_shift (v : Std.U64) (k : Nat) (h : k < 64) :
    byte (UScalar.cast .U8 (⟨v.bv.ushiftRight k⟩ : Std.U64)) = (lane v >>> k.toUInt64).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  simp only [byte, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, lane, UScalar.cast,
    BitVec.ushiftRight_eq', UInt8.toBitVec_ofBitVec]
  have hk : (k.toUInt64.toBitVec % 64).toNat = k := by
    simp [BitVec.toNat_umod, Nat.toUInt64]; omega
  rw [hk]
  rfl

/-- Byte `j` of the `Bytes` of a list is the byte of its element `j`. -/
theorem byteAt_bytes (l : List Std.U8) (j : Nat) (h : j < l.length) :
    EthLib.Base.byteAtOrZero (bytes l) j = byte (l[j]'h) := by
  simp [EthLib.Base.byteAtOrZero, bytes, h]

/-- A shift by a `UInt64` below 64 is the shift by its value. -/
theorem shl_lit (x : BitVec 64) (k : UInt64) (hk : k.toNat < 64) :
    x <<< (k.toBitVec % 64) = x <<< k.toNat := by
  rw [BitVec.shiftLeft_eq']
  congr 1
  simp [BitVec.toNat_umod]; omega

/-- **`load_lane_40`** reads the little-endian lane of 8 bytes at `off`: EthLib's `laneAt`. -/
theorem load_lane_40_spec (src : Array Std.U8 40#usize) (off : Std.Usize) (h : off.val + 8 ≤ 40) :
    keccak40.load_lane_40 src off ⦃ x =>
      lane x = EthLib.Cryptography.Hash.Keccak.Internal.laneAt (bytes src.val) off.val ⦄ := by
  unfold keccak40.load_lane_40
  step*
  rw [← UInt64.toBitVec_inj]
  simp only [lane, UScalar.bv_or, *]
  simp (disch := scalar_tac) only [EthLib.Cryptography.Hash.Keccak.Internal.laneAt, byteAt_bytes,
    UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  simp (disch := decide) only [shl_lit]
  simp only [byte, UScalar.cast, UInt8.toBitVec_ofBitVec, BitVec.zeroExtend_eq_setWidth]
  rfl

/-- **`squeeze_40`** writes bytes 0 to 39 of the state, least significant byte of each lane
first: EthLib's `State.byte`. -/
theorem squeeze_40_spec (s : keccak40.State) :
    keccak40.squeeze_40 s ⦃ out =>
      bytes out.val = ⟨((List.range 40).map (toE s).byte).toArray⟩ ⦄ := by
  unfold keccak40.squeeze_40
  simp (disch := decide) only [lane_byte_eq, bind_ok, WP.spec_ok]
  simp only [bytes, Array.make_val, List.map_cons, List.map_nil]
  simp (disch := decide) only [byte_cast_shift]
  rfl

/-! ## EthLib's side: SHAKE256 of an 80-byte message -/

section
open EthLib.Cryptography.Hash.Keccak

/-- Bytes past the end of a string read as a zero lane. -/
theorem laneAt_past (msg : ByteArray) (i : Nat) (h : msg.size ≤ i) :
    Internal.laneAt msg i = 0 := by
  have hz : ∀ t, EthLib.Base.byteAtOrZero msg (i + t) = 0 := by
    intro t
    simp only [EthLib.Base.byteAtOrZero]
    simp only [show ¬ i + t < msg.size by omega, ↓reduceDIte]
  have h0 : EthLib.Base.byteAtOrZero msg i = 0 := by simpa using hz 0
  simp only [Internal.laneAt, h0, hz]
  decide

/-- The state that SHAKE256 permutes for an 80-byte message: the message in lanes 0 to 9, the
suffix byte `0x1F` in lane 10 and the last padding bit in lane 16. -/
def absorbed80 (msg : ByteArray) : State :=
  ⟨Internal.laneAt msg 0, Internal.laneAt msg 8, Internal.laneAt msg 16, Internal.laneAt msg 24,
    Internal.laneAt msg 32, Internal.laneAt msg 40, Internal.laneAt msg 48, Internal.laneAt msg 56,
    Internal.laneAt msg 64, Internal.laneAt msg 72, 0x1F, 0, 0, 0, 0, 0, 0x8000000000000000,
    0, 0, 0, 0, 0, 0, 0, 0⟩

/-- An 80-byte message is absorbed in one block, with one permutation. -/
theorem spongeAbsorb80 (msg : ByteArray) (h : msg.size = 80) :
    Id.run (Internal.spongeAbsorb (fun S => pure (keccakF S)) RATE_256 0x1F msg.size
      (Internal.laneAt msg)) = keccakF (absorbed80 msg) := by
  rw [h]
  simp only [Internal.spongeAbsorb, Internal.stateBeforeLastPermutation, Internal.absorbBlocks,
    Internal.absorbBlock, Internal.blockLane, Internal.xorBlockByte, RATE_256,
    Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub, Nat.reduceLeDiff,
    ↓reduceIte, Id.run, bind_pure_comp, State.zero, State.xorLane,
    laneAt_past msg 80 (by omega), laneAt_past msg 88 (by omega), laneAt_past msg 96 (by omega),
    laneAt_past msg 104 (by omega), laneAt_past msg 112 (by omega),
    laneAt_past msg 120 (by omega), laneAt_past msg 128 (by omega)]
  simp only [map_pure, UInt64.zero_xor, UInt64.xor_zero]
  rfl

/-- Within a block, squeezing `n` bytes from byte `p` appends bytes `p` to `p + n - 1` of the
state, with no permutation. -/
theorem squeezeBytes_within (f : State → State) (rate : Nat) (S : State) :
    ∀ n p (out : ByteArray), p + n < rate →
      Internal.squeezeBytes f rate n S p out =
        ⟨out.data ++ ((List.range' p n).map S.byte).toArray⟩ := by
  intro n
  induction n with
  | zero => intro p out _; simp [Internal.squeezeBytes]
  | succ n ih =>
    intro p out h
    rw [Internal.squeezeBytes]
    simp only [show p + 1 < rate by omega, ↓reduceIte]
    rw [ih (p + 1) _ (by omega)]
    simp [ByteArray.push, List.range'_succ]

/-- **SHAKE256 with 40 bytes of output of an 80-byte message** is bytes 0 to 39 of one
Keccak-f[1600] of `absorbed80`. -/
theorem shake256_80 (msg : ByteArray) (h : msg.size = 80) :
    shake256 msg 40 = ⟨((List.range 40).map (keccakF (absorbed80 msg)).byte).toArray⟩ := by
  simp only [shake256]
  rw [spongeAbsorb80 msg h, squeezeBytes_within _ _ _ 40 0 _ (by decide)]
  simp [List.range_eq_range']
  rfl

/-- A byte of a concatenation is a byte of its first or of its second part. -/
theorem byteAt_append (a b : ByteArray) (k : Nat) :
    EthLib.Base.byteAtOrZero (a ++ b) k =
      if k < a.size then EthLib.Base.byteAtOrZero a k
      else EthLib.Base.byteAtOrZero b (k - a.size) := by
  unfold EthLib.Base.byteAtOrZero
  by_cases hk : k < a.size
  · have h1 : k < (a ++ b).size := by rw [ByteArray.size_append]; omega
    simp only [h1, hk, ↓reduceDIte, ↓reduceIte, ByteArray.getElem_append_left hk]
  · by_cases hk2 : k - a.size < b.size
    · have h1 : k < (a ++ b).size := by rw [ByteArray.size_append]; omega
      simp only [h1, hk, hk2, ↓reduceDIte, ↓reduceIte,
        ByteArray.getElem_append_right (Nat.le_of_not_lt hk)]
    · have h1 : ¬ k < (a ++ b).size := by rw [ByteArray.size_append]; omega
      simp only [h1, hk, hk2, ↓reduceDIte, ↓reduceIte]

/-- A lane inside the first part of a concatenation is that of the first part. -/
theorem laneAt_append_left (a b : ByteArray) (i : Nat) (h : i + 8 ≤ a.size) :
    Internal.laneAt (a ++ b) i = Internal.laneAt a i := by
  simp only [Internal.laneAt, byteAt_append]
  simp only [show i < a.size by omega, show i + 1 < a.size by omega,
    show i + 2 < a.size by omega, show i + 3 < a.size by omega, show i + 4 < a.size by omega,
    show i + 5 < a.size by omega, show i + 6 < a.size by omega, show i + 7 < a.size by omega,
    ↓reduceIte]

/-- A lane past the first part of a concatenation is a lane of the second part. -/
theorem laneAt_append_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) :
    Internal.laneAt (a ++ b) i = Internal.laneAt b (i - a.size) := by
  simp only [Internal.laneAt, byteAt_append]
  simp only [show ¬ i < a.size by omega, show ¬ i + 1 < a.size by omega,
    show ¬ i + 2 < a.size by omega, show ¬ i + 3 < a.size by omega,
    show ¬ i + 4 < a.size by omega, show ¬ i + 5 < a.size by omega,
    show ¬ i + 6 < a.size by omega, show ¬ i + 7 < a.size by omega, ↓reduceIte,
    show i + 1 - a.size = i - a.size + 1 by omega, show i + 2 - a.size = i - a.size + 2 by omega,
    show i + 3 - a.size = i - a.size + 3 by omega, show i + 4 - a.size = i - a.size + 4 by omega,
    show i + 5 - a.size = i - a.size + 5 by omega, show i + 6 - a.size = i - a.size + 6 by omega,
    show i + 7 - a.size = i - a.size + 7 by omega]

end

end Libssz.Eip8526.Keccak

namespace Libssz.Eip8526

open Keccak in
/-- **`shake256_pair_40` is `combine40`**: FIPS 202 `SHAKE256(left ‖ right, 320)`. -/
@[step]
theorem shake256_pair_40.spec (left right : Node) :
    keccak40.shake256_pair_40 left right ⦃ out =>
      bytes out.val = Eip8526.combine40 (bytes left.val) (bytes right.val) ⦄ := by
  unfold keccak40.shake256_pair_40
  step with load_lane_40_spec left 0#usize (by simp) as ⟨ i, hi ⟩
  step with load_lane_40_spec left 8#usize (by simp) as ⟨ i1, hi1 ⟩
  step with load_lane_40_spec left 16#usize (by simp) as ⟨ i2, hi2 ⟩
  step with load_lane_40_spec left 24#usize (by simp) as ⟨ i3, hi3 ⟩
  step with load_lane_40_spec left 32#usize (by simp) as ⟨ i4, hi4 ⟩
  step with load_lane_40_spec right 0#usize (by simp) as ⟨ i5, hi5 ⟩
  step with load_lane_40_spec right 8#usize (by simp) as ⟨ i6, hi6 ⟩
  step with load_lane_40_spec right 16#usize (by simp) as ⟨ i7, hi7 ⟩
  step with load_lane_40_spec right 24#usize (by simp) as ⟨ i8, hi8 ⟩
  step with load_lane_40_spec right 32#usize (by simp) as ⟨ i9, hi9 ⟩
  simp only [lift, bind_ok, keccak_f1600_eq]
  apply WP.spec_mono (squeeze_40_spec _)
  intro out hout
  rw [hout, toE_ofE, Eip8526.combine40, Eip8526.shake256_320, shake256_80 _ (by simp)]
  -- Both sides squeeze the same permutation; it remains to compare the two states it permutes.
  have hsz : (bytes left.val).size = 40 := by simp
  have key : ∀ X : keccak40.State, toE X = absorbed80 (bytes left.val ++ bytes right.val) →
      (⟨((List.range 40).map (EthLib.Cryptography.Hash.Keccak.keccakF (toE X)).byte).toArray⟩ :
        ByteArray) =
      ⟨((List.range 40).map (EthLib.Cryptography.Hash.Keccak.keccakF
        (absorbed80 (bytes left.val ++ bytes right.val))).byte).toArray⟩ := by
    intro X h
    rw [h]
  apply key
  unfold keccak40.SHAKE256_SUFFIX
  simp only [toE, absorbed80, hi, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9,
    laneAt_append_left (bytes left.val) (bytes right.val) 0 (by omega),
    laneAt_append_left (bytes left.val) (bytes right.val) 8 (by omega),
    laneAt_append_left (bytes left.val) (bytes right.val) 16 (by omega),
    laneAt_append_left (bytes left.val) (bytes right.val) 24 (by omega),
    laneAt_append_left (bytes left.val) (bytes right.val) 32 (by omega),
    laneAt_append_right (bytes left.val) (bytes right.val) 40 (by omega),
    laneAt_append_right (bytes left.val) (bytes right.val) 48 (by omega),
    laneAt_append_right (bytes left.val) (bytes right.val) 56 (by omega),
    laneAt_append_right (bytes left.val) (bytes right.val) 64 (by omega),
    laneAt_append_right (bytes left.val) (bytes right.val) 72 (by omega), hsz]
  rfl

end Libssz.Eip8526
