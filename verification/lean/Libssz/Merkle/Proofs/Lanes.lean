module
public import Libssz.Merkle.WideIntrinsics
public import Libssz.Merkle.Proofs.Pair
@[expose] public section

/-!
# The instructions of the wide kernels, lane by lane

What each step of `avx2.rs` and `avx512.rs` leaves in lane `l`, in terms of EthLib's words. All
of it is on `n` lanes, so both kernels use the same lemmas. No Rust code appears here.
-/

namespace Libssz.Merkle.Wide

open EthLib.Cryptography.Hash.Sha256

variable {n : Nat}

/-! ## One lane of each instruction -/

theorem lane_eq (a : Vector UInt32 n) (l : Nat) (h : l < n) : lane a l = a[l] := by
  simp [lane, h]

theorem add_get (a b : Vector UInt32 n) (l : Nat) (h : l < n) : (add a b)[l] = a[l] + b[l] := by
  simp [add]
theorem and_get (a b : Vector UInt32 n) (l : Nat) (h : l < n) :
    (and a b)[l] = a[l] &&& b[l] := by simp [and]
theorem or_get (a b : Vector UInt32 n) (l : Nat) (h : l < n) :
    (or a b)[l] = a[l] ||| b[l] := by simp [or]
theorem xor_get (a b : Vector UInt32 n) (l : Nat) (h : l < n) :
    (xor a b)[l] = a[l] ^^^ b[l] := by simp [xor]
theorem srli_get (imm : Nat) (a : Vector UInt32 n) (l : Nat) (h : l < n) (hi : imm < 32) :
    (srli imm a)[l] = a[l] >>> UInt32.ofNat imm := by simp [srli, hi]
theorem slli_get (imm : Nat) (a : Vector UInt32 n) (l : Nat) (h : l < n) (hi : imm < 32) :
    (slli imm a)[l] = a[l] <<< UInt32.ofNat imm := by simp [slli, hi]
theorem ror_get (imm : Nat) (a : Vector UInt32 n) (l : Nat) (h : l < n) (h0 : 0 < imm)
    (hi : imm < 32) : (ror imm a)[l] = Intrinsics.rotr a[l] (UInt32.ofNat imm) := by
  simp [ror, Nat.mod_eq_of_lt hi, Nat.ne_of_gt h0]
theorem ternary_get (imm : Nat) (a b c : Vector UInt32 n) (l : Nat) (h : l < n) :
    (ternary imm a b c)[l] = ternaryWord imm a[l] b[l] c[l] := by simp [ternary]
theorem splat_get (x : Int32) (l : Nat) (h : l < n) :
    (splat x : Vector UInt32 n)[l] = x.toUInt32 := by simp [splat]

/-! ## The boolean functions -/

/-- Two words are equal if they have the same bits. -/
theorem word_ext (x y : UInt32)
    (h : ∀ i, i < 32 → x.toBitVec.getLsbD i = y.toBitVec.getLsbD i) : x = y :=
  UInt32.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq h)

theorem choose_xor (x y z : UInt32) : z ^^^ (x &&& (y ^^^ z)) = ch x y z := by
  apply word_ext
  intro i hi
  simp only [ch, UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> cases z.toBitVec.getLsbD i <;> rfl

theorem majority_xor (x y z : UInt32) : y ^^^ ((x ^^^ y) &&& (y ^^^ z)) = maj x y z := by
  apply word_ext
  intro i hi
  simp only [maj, UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> cases z.toBitVec.getLsbD i <;> rfl

/-- A bit of `ternaryWord`: the bit of `imm` that the three bits select. -/
theorem ternaryWord_bit (imm : Nat) (a b c : UInt32) (i : Nat) (hi : i < 32) :
    (ternaryWord imm a b c).toBitVec.getLsbD i =
      imm.testBit ((if a.toBitVec.getLsbD i then 4 else 0) +
        (if b.toBitVec.getLsbD i then 2 else 0) + (if c.toBitVec.getLsbD i then 1 else 0)) := by
  have row (p : Bool) (x : UInt32) :
      (if p then x else (0 : UInt32)).toBitVec.getLsbD i = (p && x.toBitVec.getLsbD i) := by
    cases p <;> simp
  have lit (w : Bool) (x : UInt32) :
      (literal w x).toBitVec.getLsbD i = (x.toBitVec.getLsbD i == w) := by
    cases w
    · simp only [literal, UInt32.toBitVec_not, BitVec.getLsbD_not, hi, decide_true,
        Bool.true_and, Bool.false_eq_true, ite_false]
      cases x.toBitVec.getLsbD i <;> rfl
    · simp only [literal, ite_true]
      cases x.toBitVec.getLsbD i <;> rfl
  simp only [ternaryWord, UInt32.toBitVec_or, UInt32.toBitVec_and, BitVec.getLsbD_or,
    BitVec.getLsbD_and, row, lit]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;>
    simp [Nat.testBit_succ]

theorem ternary_not (x : UInt32) : ternaryWord 0x55 x x x = ~~~x := by
  apply word_ext
  intro i hi
  rw [ternaryWord_bit _ _ _ _ _ hi]
  simp only [UInt32.toBitVec_not, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.toBitVec.getLsbD i <;> rfl

/-- The subtraction of `avx512.rs`, which has no subtraction instruction to trust. -/
theorem not_add_not (x y : UInt32) : ~~~(~~~x + y) = x - y := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have hx := x.toBitVec.isLt
  have hy := y.toBitVec.isLt
  simp only [UInt32.toBitVec_not, UInt32.toBitVec_add, UInt32.toBitVec_sub, BitVec.toNat_not,
    BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem ternary_ch (x y z : UInt32) : ternaryWord 0xca x y z = ch x y z := by
  apply word_ext
  intro i hi
  rw [ternaryWord_bit _ _ _ _ _ hi]
  simp only [ch, UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> cases z.toBitVec.getLsbD i <;> decide

theorem ternary_maj (x y z : UInt32) : ternaryWord 0xe8 x y z = maj x y z := by
  apply word_ext
  intro i hi
  rw [ternaryWord_bit _ _ _ _ _ hi]
  simp only [maj, UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> cases z.toBitVec.getLsbD i <;> decide

theorem ternary_xor (x y z : UInt32) : ternaryWord 0x96 x y z = x ^^^ y ^^^ z := by
  apply word_ext
  intro i hi
  rw [ternaryWord_bit _ _ _ _ _ hi]
  simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> cases z.toBitVec.getLsbD i <;> decide

/-! ## The byte swap -/

/-- Byte `i` of a word, the least significant first. -/
def wordByte (x : UInt32) (i : Nat) : UInt8 := UInt8.ofNat (x.toNat / 2 ^ (8 * i))

/-- The word with its four bytes in the opposite order. -/
def swapWord (x : UInt32) : UInt32 :=
  big32 (wordByte x 0) (wordByte x 1) (wordByte x 2) (wordByte x 3)

theorem big32_eq (b0 b1 b2 b3 : UInt8) :
    big32 b0 b1 b2 b3 = UInt32.ofNat (b3.toNat + 2 ^ 8 * b2.toNat + 2 ^ 16 * b1.toNat +
      2 ^ 24 * b0.toNat) := by
  apply UInt32.toNat_inj.mp
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  have e : (big32 b0 b1 b2 b3).toNat =
      ((b0.toNat <<< 24 ||| b1.toNat <<< 16) ||| b2.toNat <<< 8) ||| b3.toNat := by
    simp only [big32, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
      UInt32.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have s1 : b0.toNat <<< 24 ||| b1.toNat <<< 16 = (b0.toNat * 2 ^ 8 + b1.toNat) <<< 16 := by
    rw [show b0.toNat <<< 24 = (b0.toNat <<< 8) <<< 16 by rw [← Nat.shiftLeft_add],
      ← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add_eq_or_of_lt h1]
    simp only [Nat.shiftLeft_eq]
  have s2 : (b0.toNat * 2 ^ 8 + b1.toNat) <<< 16 ||| b2.toNat <<< 8 =
      ((b0.toNat * 2 ^ 8 + b1.toNat) * 2 ^ 8 + b2.toNat) <<< 8 := by
    rw [show (b0.toNat * 2 ^ 8 + b1.toNat) <<< 16 =
        ((b0.toNat * 2 ^ 8 + b1.toNat) <<< 8) <<< 8 by rw [← Nat.shiftLeft_add],
      ← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add_eq_or_of_lt h2]
    simp only [Nat.shiftLeft_eq]
  rw [s1, s2, ← Nat.shiftLeft_add_eq_or_of_lt h3, Nat.shiftLeft_eq]
  omega

/-- The bytes of a word given by its four bytes. -/
theorem wordByte_join (b0 b1 b2 b3 : UInt8) :
    let x := UInt32.ofNat (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat)
    wordByte x 0 = b0 ∧ wordByte x 1 = b1 ∧ wordByte x 2 = b2 ∧ wordByte x 3 = b3 := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.toNat_inj.mp
     simp only [wordByte, UInt8.toNat_ofNat', UInt32.toNat_ofNat']
     omega)

/-- The order that `swap_bytes` gives to `VPSHUFB`. -/
def swapOrder : M128 := #v[0x00010203, 0x04050607, 0x08090a0b, 0x0c0d0e0f]

/-- `swap_bytes`: every lane with its bytes in the opposite order. -/
theorem shuffle_swap (a : Vector UInt32 n) (l : Nat) (h : l < n) :
    (shuffleBytes a (broadcast128 swapOrder))[l] = swapWord a[l] := by
  have hord : ∀ j, j < 4 → byte (broadcast128 swapOrder : Vector UInt32 n) (4 * l + j) =
      UInt8.ofNat (4 * (l % 4) + (3 - j)) := by
    intro j hj
    have e1 : (4 * l + j) / 4 = l := by omega
    have e2 : (4 * l + j) % 4 = j := by omega
    have e3 : lane (broadcast128 swapOrder : Vector UInt32 n) l = lane swapOrder (l % 4) := by
      rw [lane_eq _ _ h]; simp [broadcast128]
    rw [byte, e1, e2, e3]
    have hq : l % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize l % 4 = q at hq
    interval_cases q <;> interval_cases j <;> decide +kernel
  have hout : ∀ j, j < 4 →
      (let o := (byte (broadcast128 swapOrder : Vector UInt32 n) (4 * l + j)).toNat
       if 128 ≤ o then 0 else (byte a ((4 * l + j) / 16 * 16 + o % 16)).toNat) =
        (wordByte a[l] (3 - j)).toNat := by
    intro j hj
    have ho : (UInt8.ofNat (4 * (l % 4) + (3 - j))).toNat = 4 * (l % 4) + (3 - j) := by
      rw [UInt8.toNat_ofNat']; omega
    simp only [hord j hj, ho]
    rw [ite_eq_right (by omega), byte, wordByte,
      show ((4 * l + j) / 16 * 16 + (4 * (l % 4) + (3 - j)) % 16) / 4 = l by omega,
      show ((4 * l + j) / 16 * 16 + (4 * (l % 4) + (3 - j)) % 16) % 4 = 3 - j by omega,
      lane_eq _ _ h]
  have h0 := hout 0 (by decide)
  have h1 := hout 1 (by decide)
  have h2 := hout 2 (by decide)
  have h3 := hout 3 (by decide)
  simp only [Nat.add_zero, Nat.sub_zero, Nat.reduceSub] at h0 h1 h2 h3
  simp only [shuffleBytes, Vector.getElem_ofFn, h0, h1, h2, h3]
  rw [swapWord, big32_eq]

/-- Loading four bytes and swapping them reads a big-endian word. -/
theorem swap_load (bytes : Nat → UInt8) (l : Nat) (h : l < 4) :
    swapWord (lane (load_bytes bytes) l) =
      big32 (bytes (4 * l)) (bytes (4 * l + 1)) (bytes (4 * l + 2)) (bytes (4 * l + 3)) := by
  obtain ⟨h0, h1, h2, h3⟩ := wordByte_join (bytes (4 * l)) (bytes (4 * l + 1)) (bytes (4 * l + 2))
    (bytes (4 * l + 3))
  rw [lane_eq _ _ h]
  simp only [load_bytes, Intrinsics.fromBytes, Vector.getElem_ofFn, swapWord, h0, h1, h2, h3]

/-- Swapping a word and storing it writes it big-endian. -/
theorem swap_store (x : UInt32) (i : Nat) (h : i < 4) :
    wordByte (swapWord x) i = byteAt x (UInt32.ofNat (24 - 8 * i)) := by
  have hw : ∀ j, j < 4 → wordByte x j = byteAt x (UInt32.ofNat (8 * j)) := by
    intro j hj
    apply UInt8.toNat_inj.mp
    interval_cases j <;> simp [wordByte, byteAt, Nat.shiftRight_eq_div_pow]
  obtain ⟨h0, h1, h2, h3⟩ := wordByte_join (wordByte x 3) (wordByte x 2) (wordByte x 1)
    (wordByte x 0)
  rw [swapWord, big32_eq]
  interval_cases i
  · rw [h0, hw 3 (by decide)]
  · rw [h1, hw 2 (by decide)]
  · rw [h2, hw 1 (by decide)]
  · rw [h3, hw 0 (by decide)]

/-! ## The transposition -/

theorem lane_ofFn (f : Fin n → UInt32) (k : Nat) (hk : k < n) :
    lane (Vector.ofFn f) k = f ⟨k, hk⟩ := by rw [lane_eq _ _ hk]; simp

section Unpack

variable (a b : Vector UInt32 n) (q r : Nat) (hr : r < 4) (h : 4 * q + 3 < n)

include hr h

theorem unpackLo32_lane : lane (unpackLo32 a b) (4 * q + r) =
    if r % 2 = 0 then lane a (4 * q + r / 2) else lane b (4 * q + r / 2) := by
  rw [unpackLo32, lane_ofFn _ _ (by omega)]
  simp only [show (4 * q + r) / 4 * 4 = 4 * q by omega, show (4 * q + r) % 4 = r by omega,
    show (4 * q + r) % 2 = r % 2 by omega]

theorem unpackHi32_lane : lane (unpackHi32 a b) (4 * q + r) =
    if r % 2 = 0 then lane a (4 * q + 2 + r / 2) else lane b (4 * q + 2 + r / 2) := by
  rw [unpackHi32, lane_ofFn _ _ (by omega)]
  simp only [show (4 * q + r) / 4 * 4 = 4 * q by omega, show (4 * q + r) % 4 = r by omega,
    show (4 * q + r) % 2 = r % 2 by omega]

theorem unpackLo64_lane : lane (unpackLo64 a b) (4 * q + r) =
    if r < 2 then lane a (4 * q + r % 2) else lane b (4 * q + r % 2) := by
  rw [unpackLo64, lane_ofFn _ _ (by omega)]
  simp only [show (4 * q + r) / 4 * 4 = 4 * q by omega, show (4 * q + r) % 4 = r by omega,
    show (4 * q + r) % 2 = r % 2 by omega]

theorem unpackHi64_lane : lane (unpackHi64 a b) (4 * q + r) =
    if r < 2 then lane a (4 * q + (2 + r % 2)) else lane b (4 * q + (2 + r % 2)) := by
  rw [unpackHi64, lane_ofFn _ _ (by omega)]
  simp only [show (4 * q + r) / 4 * 4 = 4 * q by omega, show (4 * q + r) % 4 = r by omega,
    show (4 * q + r) % 2 = r % 2 by omega, Nat.add_assoc]

end Unpack

/-- The four `unpack`s and four more of `transpose`: in block `q`, lane `r` of output `j` is lane
`j` of input `r`. -/
theorem transpose_get (a b c d : Vector UInt32 n) (q r : Nat) (hr : r < 4) (h : 4 * q + 3 < n) :
    let lo01 := unpackLo32 a b
    let hi01 := unpackHi32 a b
    let lo23 := unpackLo32 c d
    let hi23 := unpackHi32 c d
    let row (j : Nat) : UInt32 :=
      if r = 0 then lane a (4 * q + j) else if r = 1 then lane b (4 * q + j)
      else if r = 2 then lane c (4 * q + j) else lane d (4 * q + j)
    lane (unpackLo64 lo01 lo23) (4 * q + r) = row 0 ∧
    lane (unpackHi64 lo01 lo23) (4 * q + r) = row 1 ∧
    lane (unpackLo64 hi01 hi23) (4 * q + r) = row 2 ∧
    lane (unpackHi64 hi01 hi23) (4 * q + r) = row 3 := by
  interval_cases r <;>
    simp (disch := omega) only [unpackLo64_lane, unpackHi64_lane, unpackLo32_lane,
      unpackHi32_lane] <;>
    simp [Nat.add_assoc]

end Libssz.Merkle.Wide

namespace Libssz.Merkle

/-- Block `q` of a vector: four lanes. -/
def blockOf {n : Nat} (x : Vector UInt32 n) (q : Nat) : M128 :=
  #v[Wide.lane x (4 * q), Wide.lane x (4 * q + 1), Wide.lane x (4 * q + 2), Wide.lane x (4 * q + 3)]

end Libssz.Merkle
