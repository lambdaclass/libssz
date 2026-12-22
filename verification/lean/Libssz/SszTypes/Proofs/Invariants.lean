module
public import Libssz.SszTypes.Proofs.ProgressiveBits
import all Aeneas.Data.List.List
import all Aeneas.Std.Scalar.SaturatingOps
import all Aeneas.Std.Alloc.Vec
@[expose] public section

/-!
# What the constructors and mutators keep

The encode and `hash_tree_root` theorems of the collections assume what the API promises:

* a list holds at most `N` items, and a vector exactly `N`;
* the bytes of a bitfield are the canonical packing of its bits (`Canon`), and a bitlist has at
  most `N` of them.

Here these constructors and mutators are shown to keep that, and to do what they say to the
bits (`set` changes one bit, `push` appends one, `get` reads one, `count_ones` counts the ones):

* `SszBitlist`: `new`, `with_length`, `get`, `set`, `push`, `count_ones`, `try_from`;
* `SszBitvector`: `new`, `get`, `set`, `count_ones`;
* `ProgressiveBitlist`: `with_length`, `set`, `push`;
* `SszList`: `push`, `try_from`; `SszVector`: `try_from`.

`Packs l bits` says it in Rust bytes: `l` has `⌈n / 8⌉` bytes, and bit `o` of byte `j` is bit
`8 j + o` of `bits`, or zero past the end. It is `Canon` (`packs_iff`).
-/

open Aeneas Aeneas.Std Result
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.SszTypes

/-! ## Packed bits -/

/-- The bytes `l` pack `bits`: there are `⌈n / 8⌉` of them, and bit `o` of byte `j` is bit
`8 j + o` of `bits`, or zero past the end. -/
def Packs (l : List Std.U8) (bits : Array Bool) : Prop :=
  l.length = (bits.size + 7) / 8 ∧
    ∀ j (hj : j < l.length) o, o < 8 → (l[j]'hj).val.testBit o = bits[j * 8 + o]?.getD false

/-- **Packed bits are canonical bytes**, and `unpackBits` reads the bits back; and the converse. -/
theorem packs_iff (l : List Std.U8) (bits : Array Bool) :
    Packs l bits ↔ Canon (bytes l) bits.size ∧ unpackBits (bytes l) bits.size = bits := by
  constructor
  · rintro ⟨hlen, hb⟩
    have hun : unpackBits (bytes l) bits.size = bits := by
      apply Array.ext
      · simp
      · intro p h1 h2
        rw [unpackBits_get _ _ _ h2]
        have hj : p / 8 < l.length := by omega
        rw [Array.getElem?_eq_getElem (by simpa using hj), Option.getD_some,
          Libssz.SszTypes.bytes_getElem, Libssz.Proofs.byte_toNat,
          hb _ hj _ (Nat.mod_lt _ (by norm_num)), show p / 8 * 8 + p % 8 = p by omega,
          Array.getElem?_eq_getElem h2, Option.getD_some]
    refine ⟨?_, hun⟩
    unfold Canon
    rw [hun]
    apply Array.ext
    · simp [packBits, hlen]
    · intro i h1 h2
      apply byte_eq_of_testBit
      intro o ho
      have hi : i < l.length := by simpa using h2
      rw [packBits_testBit _ _ _ _ (by simpa [packBits] using h1) ho,
        Libssz.SszTypes.bytes_getElem, Libssz.Proofs.byte_toNat, hb _ hi _ ho]
  · rintro ⟨hc, hun⟩
    have hs := hc.size
    simp only [Libssz.Proofs.bytes_size] at hs
    refine ⟨hs, fun j hj o ho => ?_⟩
    have e := congrArg (fun C : Bytes => (C[j]?.getD 0).toNat.testBit o) hc
    have hk : j < (packBits (unpackBits (bytes l) bits.size) ((bits.size + 7) / 8)).size := by
      simp [packBits]; omega
    simp only [Array.getElem?_eq_getElem (show j < (bytes l).size by simpa using hj),
      Array.getElem?_eq_getElem hk, Option.getD_some] at e
    rw [packBits_testBit _ _ _ _ (by omega) ho, hun, Libssz.SszTypes.bytes_getElem,
      Libssz.Proofs.byte_toNat] at e
    exact e.symm

/-- The canonical bytes of a bitfield pack its bits. -/
theorem Canon.packs {l : List Std.U8} {n : Nat} (hc : Canon (bytes l) n) :
    Packs l (unpackBits (bytes l) n) := by
  have h := (packs_iff l (unpackBits (bytes l) n)).mpr
  simp only [unpackBits_size] at h
  exact h ⟨hc, trivial⟩

/-- Zero bytes pack zero bits. -/
theorem packs_zeros (n : Nat) :
    Packs (List.replicate ((n + 7) / 8) 0#u8) (Array.replicate n false) := by
  refine ⟨by simp, fun j hj o ho => ?_⟩
  simp only [List.getElem_replicate]
  by_cases h : j * 8 + o < n
  · simp [Array.getElem?_eq_getElem (show j * 8 + o < (Array.replicate n false).size by simpa)]
  · have : (Array.replicate n false).size ≤ j * 8 + o := by simp; omega
    simp [Array.getElem?_eq_none this]

/-- `⌈len / 8⌉` zero bytes, as the constructors build them: the bytes of `len` zero bits. -/
theorem zeros.spec (len k : Std.Usize) (hk : k.val = len.val ⌈/⌉ 8) :
    libssz_types.smallvec.SmallVec.from_elem (libssz_types.ArrayT64.Insts.SmallvecArray Std.U8)
      core.clone.CloneU8 0#u8 k ⦃ v =>
      Canon (bytes v.val) len.val ∧
        unpackBits (bytes v.val) len.val = Array.replicate len.val false ⦄ := by
  simp only [libssz_types.smallvec.SmallVec.from_elem]
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 k rfl as ⟨ v, hv, _ ⟩
  have hk' : k.val = (len.val + 7) / 8 := by
    rw [hk, Nat.ceilDiv_eq_add_pred_div]; rfl
  have h := (packs_iff _ _).mp (hv ▸ hk' ▸ packs_zeros len.val)
  simpa using h

/-! ## Constructors -/

/-- **`SszBitlist::new`**: no bits, and the invariant. -/
theorem SszBitlist.new.spec (N : Std.Usize) :
    libssz_types.bitlist.SszBitlist.new N ⦃ x => x.len.val = 0 ∧ BlInv x ⦄ := by
  unfold libssz_types.bitlist.SszBitlist.new
  simp only [libssz_types.smallvec.SmallVec.new, bind_ok, WP.spec_ok]
  refine ⟨rfl, ?_, by simp⟩
  simp [Canon, bytes, packBits, unpackBits]

/-- **`SszBitlist::with_length`**: `len` zero bits and the invariant if `len ≤ N`, otherwise
`OverCapacity { max: N, got: len }`. -/
theorem SszBitlist.with_length.spec (N len : Std.Usize) :
    libssz_types.bitlist.SszBitlist.with_length N len ⦃ r =>
      match r with
      | .Ok x => x.len = len ∧ BlInv x ∧
          unpackBits (bytes x.bytes.val) x.len.val = Array.replicate len.val false
      | .Err e => N.val < len.val ∧ e = .OverCapacity N len ⦄ := by
  unfold libssz_types.bitlist.SszBitlist.with_length
  split_ifs with h
  · simp only [WP.spec_ok]
    exact ⟨by scalar_tac, trivial⟩
  · step as ⟨ k, hk ⟩
    apply WP.spec_bind (zeros.spec len k hk)
    rintro v ⟨hc, hu⟩
    simp only [WP.spec_ok]
    exact ⟨trivial, ⟨hc, by scalar_tac⟩, hu⟩

/-- **`SszBitvector::new`**: `N` zero bits, in canonical bytes. -/
theorem SszBitvector.new.spec (N : Std.Usize) :
    libssz_types.bitvector.SszBitvector.new N ⦃ x =>
      Canon (bytes x.bytes.val) N.val ∧
        unpackBits (bytes x.bytes.val) N.val = Array.replicate N.val false ⦄ := by
  unfold libssz_types.bitvector.SszBitvector.new libssz_types.bitvector.SszBitvector.BYTE_LEN
  step as ⟨ k, hk ⟩
  apply WP.spec_bind (zeros.spec N k hk)
  rintro v ⟨hc, hu⟩
  simp only [WP.spec_ok]
  exact ⟨hc, hu⟩

/-- **`ProgressiveBitlist::with_length`**: `len` zero bits, in canonical bytes. -/
theorem ProgressiveBitlist.with_length.spec (len : Std.Usize) :
    libssz_types.progressive_bitlist.ProgressiveBitlist.with_length len ⦃ x =>
      x.len = len ∧ Canon (bytes x.bytes.val) len.val ∧
        unpackBits (bytes x.bytes.val) len.val = Array.replicate len.val false ⦄ := by
  unfold libssz_types.progressive_bitlist.ProgressiveBitlist.with_length
  step as ⟨ k, hk ⟩
  apply WP.spec_bind (zeros.spec len k hk)
  rintro v ⟨hc, hu⟩
  simp only [WP.spec_ok]
  exact ⟨trivial, hc, hu⟩

/-! ## Reading a bit -/

/-- `(b >> k) & 1 == 1` is bit `k` of `b`. -/
theorem and_one_testBit (b i1 : Std.U8) (k : Nat) (h : i1.val = b.val >>> k) :
    decide (i1 &&& 1#u8 = 1#u8) = b.val.testBit k := by
  have e : (i1 &&& 1#u8 = 1#u8) ↔ (i1 &&& 1#u8).val = 1 := by
    constructor
    · intro h1; rw [h1]; rfl
    · intro h1; apply UScalar.eq_of_val_eq; rw [h1]; rfl
  have h1 : (i1 &&& 1#u8).val = (b.val >>> k) % 2 := by
    rw [UScalar.val_and, h]; exact Nat.and_one_is_mod _
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← h1]
  exact decide_eq_decide.mpr e

/-- Bit `index` of the packed bits, read in its byte. -/
theorem packs_get {l : List Std.U8} {bits : Array Bool} (hp : Packs l bits) (index : Nat)
    (hi : index < bits.size) :
    (l[index / 8]'(by rw [hp.1]; omega)).val.testBit (index % 8) = bits[index] := by
  rw [hp.2 _ _ _ (Nat.mod_lt _ (by norm_num)), show index / 8 * 8 + index % 8 = index by omega,
    Array.getElem?_eq_getElem hi, Option.getD_some]

/-- **`SszBitlist::get`**: bit `index`, or `None` past the end. -/
theorem SszBitlist.get.spec {N : Std.Usize} (x : libssz_types.bitlist.SszBitlist N)
    (index : Std.Usize) (hc : Canon (bytes x.bytes.val) x.len.val) :
    libssz_types.bitlist.SszBitlist.get x index ⦃ r =>
      r = (unpackBits (bytes x.bytes.val) x.len.val)[index.val]? ⦄ := by
  have hp := hc.packs
  unfold libssz_types.bitlist.SszBitlist.get
  split_ifs with h
  · simp only [WP.spec_ok]
    rw [Array.getElem?_eq_none (by simp; scalar_tac)]
  · simp only [libssz_types.smallvec.SmallVec.Insts.CoreOpsIndexIndex.index]
    step as ⟨ bi, hbi ⟩
    step as ⟨ k, hk ⟩
    have hbl : bi.val < x.bytes.length := by
      simp only [alloc.vec.Vec.length]; rw [hbi, hp.1, unpackBits_size]; scalar_tac
    step as ⟨ b, hb ⟩
    step as ⟨ i1, hi1 ⟩
    simp only [lift, bind_ok, WP.spec_ok]
    have hlt : index.val < (unpackBits (bytes x.bytes.val) x.len.val).size := by
      simp; scalar_tac
    rw [and_one_testBit b i1 k.val hi1, Array.getElem?_eq_getElem hlt, hb,
      getElem_eq_of rfl _ (index.val / 8) hbi, hk, packs_get hp _ hlt]

/-! ## Writing a bit -/

/-- Writing a byte whose bits are those of byte `i / 8`, but bit `i % 8` set to `v`, packs the
bits with bit `i` set to `v`. -/
theorem packs_set {l : List Std.U8} {bits : Array Bool} (hp : Packs l bits) (i : Nat)
    (hi : i < bits.size) (v : Bool) (c : Std.U8)
    (hc : ∀ o, o < 8 → c.val.testBit o =
      if o = i % 8 then v else (l[i / 8]'(by rw [hp.1]; omega)).val.testBit o) :
    Packs (l.set (i / 8) c) (bits.set i v hi) := by
  refine ⟨by simp [hp.1], fun j hj o ho => ?_⟩
  simp only [List.length_set] at hj
  by_cases hjd : j = i / 8
  · subst hjd
    rw [List.getElem_set_self, hc o ho]
    by_cases hoi : o = i % 8
    · simp only [hoi, ↓reduceIte, show i / 8 * 8 + i % 8 = i by omega]
      simp
    · simp only [hoi, ↓reduceIte]
      rw [hp.2 _ _ _ ho]
      have : i ≠ i / 8 * 8 + o := by omega
      simp [this]
  · rw [List.getElem_set_ne (Ne.symm hjd), hp.2 _ hj _ ho]
    have : i ≠ j * 8 + o := by omega
    simp [this]

/-- `packs_set` on the Rust buffer, read back as `Canon` and `unpackBits`. -/
theorem canon_set (xs : alloc.vec.Vec Std.U8) (len : Nat)
    (hp : Packs xs.val (unpackBits (bytes xs.val) len)) (index : Nat) (h : index < len)
    (bi : Std.Usize) (hbi : bi.val = index / 8) (v : Bool) (c : Std.U8)
    (hc : ∀ o, o < 8 → c.val.testBit o =
      if o = index % 8 then v else (xs.val[index / 8]'(by rw [hp.1]; simp; omega)).val.testBit o) :
    Canon (bytes (xs.set bi c).val) len ∧ unpackBits (bytes (xs.set bi c).val) len =
      (unpackBits (bytes xs.val) len).set index v (by simpa using h) := by
  have hq := (packs_iff _ _).mp (packs_set hp index (by simpa using h) v c hc)
  rw [alloc.vec.Vec.set_val_eq, hbi]
  simpa using hq

/-- Bit `o` of `b ||| (1 << k)`: bit `o` of `b`, or one at `k`. -/
theorem or_shl_testBit (b i3 : Std.U8) (k o : Nat) (hk : k < 8) (hi3 : i3.val = 1 <<< k % U8.size) :
    (b ||| i3).val.testBit o = if o = k then true else b.val.testBit o := by
  rw [UScalar.val_or, Nat.testBit_lor, hi3, one_shl_u8 _ hk, Nat.testBit_two_pow]
  by_cases h : o = k
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Bit `o` of `b &&& ~~~(1 << k)`: bit `o` of `b`, or zero at `k`. -/
theorem and_not_shl_testBit (b i3 : Std.U8) (k o : Nat) (hk : k < 8) (ho : o < 8)
    (hi3 : i3.val = 1 <<< k % U8.size) :
    (b &&& ~~~i3).val.testBit o = if o = k then false else b.val.testBit o := by
  have hcv : (b &&& ~~~i3).val = b.val &&& (255 - 2 ^ k) := by
    rw [UScalar.val_and]
    show b.val &&& (~~~i3.bv).toNat = _
    rw [BitVec.toNat_not, show i3.bv.toNat = i3.val from rfl, hi3, one_shl_u8 _ hk]
  rw [hcv, Nat.testBit_land, clear_bit_testBit _ hk _ ho]
  by_cases h : o = k
  · subst h; simp
  · simp [h]

/-- **`SszBitlist::set`**: in range, sets bit `index` to `value` and returns its old value;
out of range, returns `IndexError { index, len }` and leaves the bitlist as it is. The length,
and so `BlInv`, does not change. -/
theorem SszBitlist.set.spec {N : Std.Usize} (x : libssz_types.bitlist.SszBitlist N)
    (index : Std.Usize) (value : Bool) (hc : Canon (bytes x.bytes.val) x.len.val) :
    libssz_types.bitlist.SszBitlist.set x index value ⦃ p =>
      if h : index.val < x.len.val then
        p.1 = .Ok ((unpackBits (bytes x.bytes.val) x.len.val)[index.val]'(by simpa using h)) ∧
          p.2.len = x.len ∧ Canon (bytes p.2.bytes.val) x.len.val ∧
          unpackBits (bytes p.2.bytes.val) x.len.val =
            (unpackBits (bytes x.bytes.val) x.len.val).set index.val value (by simpa using h)
      else p.1 = .Err { index, len := x.len } ∧ p.2 = x ⦄ := by
  have hp := hc.packs
  unfold libssz_types.bitlist.SszBitlist.set
  by_cases h : index.val < x.len.val
  swap
  · have h' : index ≥ x.len := by scalar_tac
    simp only [h, h', ↓reduceDIte, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, trivial⟩
  have h' : ¬ index ≥ x.len := by scalar_tac
  simp only [h, h', ↓reduceDIte, ↓reduceIte,
    libssz_types.smallvec.SmallVec.Insts.CoreOpsIndexIndex.index,
    libssz_types.smallvec.SmallVec.Insts.CoreOpsIndexIndexMut.index_mut]
  step as ⟨ bi, hbi ⟩
  step as ⟨ k, hk ⟩
  have hbl : bi.val < x.bytes.length := by
    simp only [alloc.vec.Vec.length]; rw [hbi, hp.1, unpackBits_size]; scalar_tac
  step as ⟨ b, hb ⟩
  step as ⟨ i1, hi1 ⟩
  simp only [lift, bind_ok]
  have hlt : index.val < (unpackBits (bytes x.bytes.val) x.len.val).size := by simpa using h
  have hold : decide (i1 &&& 1#u8 = 1#u8) =
      (unpackBits (bytes x.bytes.val) x.len.val)[index.val] := by
    rw [and_one_testBit b i1 k.val hi1, hb, getElem_eq_of rfl _ (index.val / 8) hbi, hk,
      packs_get hp _ hlt]
  have hk8 : k.val < 8 := by rw [hk]; omega
  cases value
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨ i3, hi3 ⟩
    step with alloc.vec.Vec.index_mut_usize_spec x.bytes bi hbl as ⟨ i5, back, hi5, hback ⟩
    simp only [hold, hback]
    refine ⟨trivial, canon_set x.bytes _ hp _ h bi hbi false _ fun o ho => ?_⟩
    rw [and_not_shl_testBit _ _ _ _ hk8 ho hi3, hi5, getElem_eq_of rfl _ (index.val / 8) hbi, hk]
  · simp only [↓reduceIte]
    step as ⟨ i3, hi3 ⟩
    step with alloc.vec.Vec.index_mut_usize_spec x.bytes bi hbl as ⟨ i5, back, hi5, hback ⟩
    simp only [hold, hback]
    refine ⟨trivial, canon_set x.bytes _ hp _ h bi hbi true _ fun o ho => ?_⟩
    rw [or_shl_testBit _ _ _ _ hk8 hi3, hi5, getElem_eq_of rfl _ (index.val / 8) hbi, hk]

/-! ## Appending a bit -/

/-- Appending a zero bit: the same bytes, or one more zero byte when the bits fill them. -/
theorem packs_push_false {l : List Std.U8} {bits : Array Bool} (hp : Packs l bits) :
    Packs (if l.length ≤ bits.size / 8 then l ++ [0#u8] else l) (bits.push false) := by
  have hl := hp.1
  split_ifs with h
  · refine ⟨by simp; omega, fun j hj o ho => ?_⟩
    simp only [List.length_append, List.length_singleton] at hj
    rw [Array.getElem?_push]
    by_cases hj' : j < l.length
    · rw [List.getElem_append_left hj', hp.2 _ hj' _ ho]
      have : j * 8 + o ≠ bits.size := by omega
      simp [this]
    · rw [List.getElem_append_right (by omega)]
      have hj2 : j = l.length := by omega
      by_cases e : j * 8 + o = bits.size
      · simp [e]
      · simp only [e, ↓reduceIte]
        rw [Array.getElem?_eq_none (by omega)]
        simp
  · refine ⟨by simp; omega, fun j hj o ho => ?_⟩
    rw [hp.2 _ hj _ ho, Array.getElem?_push]
    by_cases e : j * 8 + o = bits.size
    · simp only [e, ↓reduceIte]
      rw [Array.getElem?_eq_none (by omega)]
      simp
    · simp only [e, ↓reduceIte]

/-- `usize::saturating_add(x, 1)`. -/
theorem saturating_add_one (x : Std.Usize) :
    (core.num.Usize.saturating_add x 1#usize).val = min (x.val + 1) Usize.max := by
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add]
  show (BitVec.ofNat _ _).toNat = _
  have h1 : (1#usize).val = 1 := rfl
  rw [BitVec.toNat_ofNat, UScalar.max_USize_eq, h1, Nat.mod_eq_of_lt, Nat.min_comm]
  have hp : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
  have : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by rw [Usize.max_def, Usize.numBits_def]
  omega

/-- **`SszBitlist::push`**: below the limit, appends `value` and keeps `BlInv`; at the limit,
returns `OverCapacity { max: N, got: len + 1 }`, the sum saturating, and leaves the bitlist as it
is. -/
theorem SszBitlist.push.spec {N : Std.Usize} (x : libssz_types.bitlist.SszBitlist N)
    (value : Bool) (hinv : BlInv x) :
    libssz_types.bitlist.SszBitlist.push x value ⦃ p =>
      if x.len.val < N.val then
        p.1 = .Ok () ∧ p.2.len.val = x.len.val + 1 ∧ BlInv p.2 ∧
          unpackBits (bytes p.2.bytes.val) p.2.len.val =
            (unpackBits (bytes x.bytes.val) x.len.val).push value
      else
        (∃ got : Std.Usize, got.val = min (x.len.val + 1) Usize.max ∧
          p.1 = .Err (.OverCapacity N got)) ∧ p.2 = x ⦄ := by
  have hp := hinv.1.packs
  unfold libssz_types.bitlist.SszBitlist.push
  by_cases h : x.len.val < N.val
  swap
  · have h' : x.len ≥ N := by scalar_tac
    simp only [h, h', ↓reduceIte, lift, bind_ok, WP.spec_ok]
    exact ⟨⟨_, saturating_add_one _, rfl⟩, trivial⟩
  have h' : ¬ x.len ≥ N := by scalar_tac
  simp only [h, h', ↓reduceIte, libssz_types.smallvec.SmallVec.len,
    libssz_types.smallvec.SmallVec.push,
    libssz_types.smallvec.SmallVec.Insts.CoreOpsIndexIndexMut.index_mut]
  step as ⟨ bi, hbi ⟩
  step as ⟨ k, hk ⟩
  have hsize : (unpackBits (bytes x.bytes.val) x.len.val).size = x.len.val := unpackBits_size ..
  have hq := packs_push_false hp
  rw [hsize] at hq
  have hblen : x.bytes.val.length = (x.len.val + 7) / 8 := by rw [hp.1, hsize]
  apply WP.spec_bind (Pₘ := fun sv : alloc.vec.Vec Std.U8 => sv.val =
      if x.bytes.val.length ≤ x.len.val / 8 then x.bytes.val ++ [0#u8] else x.bytes.val)
  · split_ifs with hb hb' hb'
    · exact alloc.vec.Vec.push_spec _ _ (by scalar_tac)
    · exfalso; simp only [alloc.vec.Vec.len] at hb; scalar_tac
    · exfalso; simp only [alloc.vec.Vec.len] at hb; scalar_tac
    · simp only [WP.spec_ok]
  intro sv hsv
  rw [← hsv] at hq
  have hpush : ∀ (c : Array Bool) (n : Nat) (hn : c.size = n) (h : n < (c.push false).size),
      (c.push false).set n value h = c.push value := by
    intro c n hn _; subst hn; apply Array.ext <;> simp [Array.getElem_set, Array.getElem_push]
    intro i hi; split_ifs <;> first | rfl | omega
  have hqi := (packs_iff _ _).mp hq
  simp only [Array.size_push, hsize] at hqi
  cases value
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    step as ⟨ len1, hlen1 ⟩
    refine ⟨hlen1, ⟨by rw [hlen1]; exact hqi.1, by scalar_tac⟩, by rw [hlen1]; exact hqi.2⟩
  · simp only [↓reduceIte]
    step as ⟨ i1, hi1 ⟩
    have hbl : bi.val < sv.length := by
      simp only [alloc.vec.Vec.length]; rw [hq.1, hbi]; simp; omega
    apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec sv bi hbl)
    rintro ⟨ i2, back ⟩ ⟨ hi2, hback ⟩
    simp only [lift, bind_ok]
    step as ⟨ len1, hlen1 ⟩
    have hk8 : k.val < 8 := by rw [hk]; omega
    have hsp : Packs sv.val (unpackBits (bytes sv.val) (x.len.val + 1)) := by rw [hqi.2]; exact hq
    have hcs := canon_set sv _ hsp x.len.val (by omega) bi hbi true (i2 ||| i1) fun o ho => by
      rw [or_shl_testBit _ _ _ _ hk8 hi1, hi2, getElem_eq_of rfl _ (x.len.val / 8) hbi, hk]
    simp only [hback]
    refine ⟨hlen1, ⟨by simp only [hlen1]; exact hcs.1, by scalar_tac⟩, ?_⟩
    rw [hlen1, hcs.2]
    simp only [hqi.2]
    exact hpush _ _ hsize _

/-! ## Counting the ones -/

/-- The ones of `bits`, counted over the positions. -/
theorem count_true_eq (bits : Array Bool) :
    bits.count true = (List.range bits.size).countP fun p => bits[p]?.getD false := by
  rw [← Array.count_toList, List.count_eq_countP]
  have : bits.toList = (List.range bits.size).map fun p => bits[p]?.getD false := by
    apply List.ext_getElem <;> simp
    intro i p; simp [Array.getElem?_eq_getElem p]
  rw [this, List.countP_map]
  rfl

/-- The sum of `popcount8` over packed bytes is the number of ones among the bits. -/
theorem packs_popcount {l : List Std.U8} {bits : Array Bool} (hp : Packs l bits) :
    (l.map fun b => Libssz.StdModel.popcount8 b.val).sum = bits.count true := by
  have step : ∀ k, k ≤ l.length →
      ((l.take k).map fun b => Libssz.StdModel.popcount8 b.val).sum =
      (List.range (k * 8)).countP fun p => bits[p]?.getD false := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        List.map_append, List.sum_append, ih (by omega), show (k + 1) * 8 = k * 8 + 8 by ring,
        List.range_add, List.countP_append, List.countP_map]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      congr 1
      rw [Libssz.StdModel.popcount8, ← List.countP_eq_length_filter]
      apply List.countP_congr
      intro o ho
      simp only [List.mem_range] at ho
      rw [hp.2 _ _ _ ho]
      rfl
  have h := step l.length le_rfl
  rw [List.take_length] at h
  rw [h, count_true_eq]
  obtain ⟨d, hd⟩ : ∃ d, l.length * 8 = bits.size + d := ⟨l.length * 8 - bits.size, by
    rw [hp.1]; omega⟩
  rw [hd, List.range_add, List.countP_append, List.countP_map, Nat.add_eq_left,
    List.countP_eq_zero]
  intro a _
  simp

/-- `<usize as Sum>::sum` over `s.iter().map(f)` from position `i`, when the closure computes
the pure function `g`: the sum, if it fits in a `usize`. -/
theorem usize_sum_map_slice {F T : Type} (inst : core.ops.function.FnMut F T Std.Usize)
    (g : T → Std.Usize) (f : F) (hg : ∀ x, inst.call_mut f x = ok (g x, f)) (s : Slice T) :
    ∀ (n i : Nat) (acc : Std.Usize), n = s.length - i → i ≤ s.length →
      acc.val + ((s.val.drop i).map fun x => (g x).val).sum ≤ Usize.max →
      Libssz.StdModel.usize_sum_from
        (libssz_codec.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorSliceIter T) inst) ⟨⟨s, i⟩, f⟩ acc ⦃ r =>
        r.val = acc.val + ((s.val.drop i).map fun x => (g x).val).sum ⦄ := by
  intro n
  induction n with
  | zero =>
    intro i acc hn hi _
    have hi' : ¬ i < s.length := by omega
    rw [Libssz.StdModel.usize_sum_from]
    simp only [libssz_codec.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator]
    rw [Libssz.Proofs.map_slice_next inst g f hg s i]
    simp [hi', List.drop_eq_nil_of_le (show s.val.length ≤ i by simpa [Slice.length] using hi')]
  | succ n ih =>
    intro i acc hn hi hb
    have hi' : i < s.length := by omega
    have hd : (s.val.drop i).map (fun x => (g x).val) =
        (g (s.val[i]'hi')).val :: (s.val.drop (i + 1)).map fun x => (g x).val := by
      rw [List.drop_eq_getElem_cons (show i < s.val.length from hi')]; rfl
    rw [hd, List.sum_cons] at hb ⊢
    rw [Libssz.StdModel.usize_sum_from]
    simp only [libssz_codec.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator]
    rw [Libssz.Proofs.map_slice_next inst g f hg s i]
    simp only [hi', ↓reduceDIte, bind_ok]
    step as ⟨ acc1, hacc1 ⟩
    apply WP.spec_mono (ih (i + 1) acc1 (by omega) (by omega) (by rw [hacc1]; omega))
    intro r hr
    rw [hr, hacc1]
    omega

/-- The closure `|b| b.count_ones() as usize`, as a function. -/
def popcountUsize (b : Std.U8) : Std.Usize :=
  UScalar.cast .Usize (U32.ofNatCore (Libssz.StdModel.popcount8 b.val)
    (by have := Libssz.StdModel.popcount8_le b.val; simp; omega))

theorem popcountUsize_val (b : Std.U8) :
    (popcountUsize b).val = Libssz.StdModel.popcount8 b.val := by
  have h8 := Libssz.StdModel.popcount8_le b.val
  simp only [popcountUsize, UScalar.cast_val_eq]
  rw [U32.ofNatCore_val_eq]
  apply Nat.mod_eq_of_lt
  have : 2 ^ 5 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) (by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])
  omega

/-- `bytes.iter().map(|b| b.count_ones() as usize).sum()` on packed bytes: the number of ones. -/
theorem sum_popcount_spec {F : Type} (inst : core.ops.function.FnMut F Std.U8 Std.Usize) (f : F)
    (hg : ∀ x, inst.call_mut f x = ok (popcountUsize x, f)) (v : alloc.vec.Vec Std.U8)
    (bits : Array Bool) (hp : Packs v.val bits) (hn : bits.size ≤ Usize.max) :
    Libssz.StdModel.usize_sum_from
      (libssz_codec.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter Std.U8) inst)
      ⟨⟨alloc.vec.Vec.deref v, 0⟩, f⟩
      0#usize ⦃ r => r.val = bits.count true ⦄ := by
  have hsum : ((alloc.vec.Vec.deref v).val.map fun x => (popcountUsize x).val).sum =
      bits.count true := by
    rw [← packs_popcount hp]
    congr 1
    have hd : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
    rw [hd]
    apply List.map_congr_left
    intro b _
    exact popcountUsize_val b
  have hc : bits.count true ≤ bits.size := Array.count_le_size
  apply WP.spec_mono (usize_sum_map_slice inst popcountUsize f hg _ _ 0 0#usize rfl
    (Nat.zero_le _) (by simp only [List.drop_zero]; rw [hsum]; simp; omega))
  intro r hr
  rw [hr]
  simp only [List.drop_zero]
  rw [hsum]
  simp

open libssz_types.bitlist.SszBitlist.count_ones.closure.Insts in
/-- **`SszBitlist::count_ones`**: the number of ones among the bits. -/
theorem SszBitlist.count_ones.spec {N : Std.Usize} (x : libssz_types.bitlist.SszBitlist N)
    (hc : Canon (bytes x.bytes.val) x.len.val) :
    libssz_types.bitlist.SszBitlist.count_ones x ⦃ r =>
      r.val = (unpackBits (bytes x.bytes.val) x.len.val).count true ⦄ := by
  unfold libssz_types.bitlist.SszBitlist.count_ones
  simp only [libssz_types.smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref,
    Libssz.SmallVecModel.deref, core.slice.Slice.iter,
    libssz_types.core.iter.traits.iterator.Iterator.map.default,
    core.iter.traits.iterator.Iterator.map.default, Libssz.StdModel.iter_map,
    libssz_types.core.iter.traits.iterator.Iterator.sum.default, Libssz.StdModel.iter_sum,
    libssz_types.Usize.Insts.CoreIterTraitsAccumSumUsize.sum, Libssz.StdModel.usize_sum, bind_ok]
  have hg : ∀ b, (CoreOpsFunctionFnMutTupleShared0U8Usize N).call_mut () b =
      ok (popcountUsize b, ()) := fun b => by
    simp [CoreOpsFunctionFnMutTupleShared0U8Usize.call_mut,
      libssz_types.core.num.U8.count_ones, Libssz.StdModel.u8_count_ones, lift, popcountUsize]
  exact sum_popcount_spec _ () hg x.bytes _ hc.packs (by simp; scalar_tac)

/-! ## `SszBitvector` and `ProgressiveBitlist` -/

/-- **`SszBitvector::get`**: bit `index`, or `None` past the end. -/
theorem SszBitvector.get.spec {N : Std.Usize} (x : libssz_types.bitvector.SszBitvector N)
    (index : Std.Usize) (hc : Canon (bytes x.bytes.val) N.val) :
    libssz_types.bitvector.SszBitvector.get x index ⦃ r =>
      r = (unpackBits (bytes x.bytes.val) N.val)[index.val]? ⦄ := by
  have hp := hc.packs
  unfold libssz_types.bitvector.SszBitvector.get
  split_ifs with h
  · simp only [WP.spec_ok]
    rw [Array.getElem?_eq_none (by simp; scalar_tac)]
  · simp only [libssz_types.smallvec.SmallVec.Insts.CoreOpsIndexIndex.index]
    step as ⟨ bi, hbi ⟩
    step as ⟨ k, hk ⟩
    have hbl : bi.val < x.bytes.length := by
      simp only [alloc.vec.Vec.length]; rw [hbi, hp.1, unpackBits_size]; scalar_tac
    step as ⟨ b, hb ⟩
    step as ⟨ i1, hi1 ⟩
    simp only [lift, bind_ok, WP.spec_ok]
    have hlt : index.val < (unpackBits (bytes x.bytes.val) N.val).size := by
      simp; scalar_tac
    rw [and_one_testBit b i1 k.val hi1, Array.getElem?_eq_getElem hlt, hb,
      getElem_eq_of rfl _ (index.val / 8) hbi, hk, packs_get hp _ hlt]

/-- **`SszBitvector::set`**: in range, sets bit `index` to `value` and returns its old value;
out of range, returns `IndexError { index, len: N }` and leaves the bitvector as it is. -/
theorem SszBitvector.set.spec {N : Std.Usize} (x : libssz_types.bitvector.SszBitvector N)
    (index : Std.Usize) (value : Bool) (hc : Canon (bytes x.bytes.val) N.val) :
    libssz_types.bitvector.SszBitvector.set x index value ⦃ p =>
      if h : index.val < N.val then
        p.1 = .Ok ((unpackBits (bytes x.bytes.val) N.val)[index.val]'(by simpa using h)) ∧
          Canon (bytes p.2.bytes.val) N.val ∧
          unpackBits (bytes p.2.bytes.val) N.val =
            (unpackBits (bytes x.bytes.val) N.val).set index.val value (by simpa using h)
      else p.1 = .Err { index, len := N } ∧ p.2 = x ⦄ := by
  have hp := hc.packs
  unfold libssz_types.bitvector.SszBitvector.set
  by_cases h : index.val < N.val
  swap
  · have h' : index ≥ N := by scalar_tac
    simp only [h, h', ↓reduceDIte, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, trivial⟩
  have h' : ¬ index ≥ N := by scalar_tac
  simp only [h, h', ↓reduceDIte, ↓reduceIte,
    libssz_types.smallvec.SmallVec.Insts.CoreOpsIndexIndex.index,
    libssz_types.smallvec.SmallVec.Insts.CoreOpsIndexIndexMut.index_mut]
  step as ⟨ bi, hbi ⟩
  step as ⟨ k, hk ⟩
  have hbl : bi.val < x.bytes.length := by
    simp only [alloc.vec.Vec.length]; rw [hbi, hp.1, unpackBits_size]; scalar_tac
  step as ⟨ b, hb ⟩
  step as ⟨ i1, hi1 ⟩
  simp only [lift, bind_ok]
  have hlt : index.val < (unpackBits (bytes x.bytes.val) N.val).size := by simpa using h
  have hold : decide (i1 &&& 1#u8 = 1#u8) = (unpackBits (bytes x.bytes.val) N.val)[index.val] := by
    rw [and_one_testBit b i1 k.val hi1, hb, getElem_eq_of rfl _ (index.val / 8) hbi, hk,
      packs_get hp _ hlt]
  have hk8 : k.val < 8 := by rw [hk]; omega
  cases value
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨ i3, hi3 ⟩
    step with alloc.vec.Vec.index_mut_usize_spec x.bytes bi hbl as ⟨ i5, back, hi5, hback ⟩
    simp only [hold, hback]
    refine ⟨trivial, canon_set x.bytes _ hp _ h bi hbi false _ fun o ho => ?_⟩
    rw [and_not_shl_testBit _ _ _ _ hk8 ho hi3, hi5, getElem_eq_of rfl _ (index.val / 8) hbi, hk]
  · simp only [↓reduceIte]
    step as ⟨ i3, hi3 ⟩
    step with alloc.vec.Vec.index_mut_usize_spec x.bytes bi hbl as ⟨ i5, back, hi5, hback ⟩
    simp only [hold, hback]
    refine ⟨trivial, canon_set x.bytes _ hp _ h bi hbi true _ fun o ho => ?_⟩
    rw [or_shl_testBit _ _ _ _ hk8 hi3, hi5, getElem_eq_of rfl _ (index.val / 8) hbi, hk]

open libssz_types.bitvector.SszBitvector.count_ones.closure.Insts in
/-- **`SszBitvector::count_ones`**: the number of ones among the bits. -/
theorem SszBitvector.count_ones.spec {N : Std.Usize} (x : libssz_types.bitvector.SszBitvector N)
    (hc : Canon (bytes x.bytes.val) N.val) :
    libssz_types.bitvector.SszBitvector.count_ones x ⦃ r =>
      r.val = (unpackBits (bytes x.bytes.val) N.val).count true ⦄ := by
  unfold libssz_types.bitvector.SszBitvector.count_ones
  simp only [libssz_types.smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref,
    Libssz.SmallVecModel.deref, core.slice.Slice.iter,
    libssz_types.core.iter.traits.iterator.Iterator.map.default,
    core.iter.traits.iterator.Iterator.map.default, Libssz.StdModel.iter_map,
    libssz_types.core.iter.traits.iterator.Iterator.sum.default, Libssz.StdModel.iter_sum,
    libssz_types.Usize.Insts.CoreIterTraitsAccumSumUsize.sum, Libssz.StdModel.usize_sum, bind_ok]
  have hg : ∀ b, (CoreOpsFunctionFnMutTupleShared0U8Usize N).call_mut () b =
      ok (popcountUsize b, ()) := fun b => by
    simp [CoreOpsFunctionFnMutTupleShared0U8Usize.call_mut,
      libssz_types.core.num.U8.count_ones, Libssz.StdModel.u8_count_ones, lift, popcountUsize]
  exact sum_popcount_spec _ () hg x.bytes _ hc.packs (by simp; scalar_tac)

/-- **`ProgressiveBitlist::set`**: in range, sets bit `index` to `value` and returns its old
value; out of range, returns `IndexError { index, len }` and leaves the bitlist as it is. The
length does not change. -/
theorem ProgressiveBitlist.set.spec (x : libssz_types.progressive_bitlist.ProgressiveBitlist)
    (index : Std.Usize) (value : Bool) (hc : Canon (bytes x.bytes.val) x.len.val) :
    libssz_types.progressive_bitlist.ProgressiveBitlist.set x index value ⦃ p =>
      if h : index.val < x.len.val then
        p.1 = .Ok ((unpackBits (bytes x.bytes.val) x.len.val)[index.val]'(by simpa using h)) ∧
          p.2.len = x.len ∧ Canon (bytes p.2.bytes.val) x.len.val ∧
          unpackBits (bytes p.2.bytes.val) x.len.val =
            (unpackBits (bytes x.bytes.val) x.len.val).set index.val value (by simpa using h)
      else p.1 = .Err { index, len := x.len } ∧ p.2 = x ⦄ := by
  have hp := hc.packs
  unfold libssz_types.progressive_bitlist.ProgressiveBitlist.set
  by_cases h : index.val < x.len.val
  swap
  · have h' : index ≥ x.len := by scalar_tac
    simp only [h, h', ↓reduceDIte, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, trivial⟩
  have h' : ¬ index ≥ x.len := by scalar_tac
  simp only [h, h', ↓reduceDIte, ↓reduceIte,
    libssz_types.smallvec.SmallVec.Insts.CoreOpsIndexIndex.index,
    libssz_types.smallvec.SmallVec.Insts.CoreOpsIndexIndexMut.index_mut]
  step as ⟨ bi, hbi ⟩
  step as ⟨ k, hk ⟩
  have hbl : bi.val < x.bytes.length := by
    simp only [alloc.vec.Vec.length]; rw [hbi, hp.1, unpackBits_size]; scalar_tac
  step as ⟨ b, hb ⟩
  step as ⟨ i1, hi1 ⟩
  simp only [lift, bind_ok]
  have hlt : index.val < (unpackBits (bytes x.bytes.val) x.len.val).size := by simpa using h
  have hold : decide (i1 &&& 1#u8 = 1#u8) =
      (unpackBits (bytes x.bytes.val) x.len.val)[index.val] := by
    rw [and_one_testBit b i1 k.val hi1, hb, getElem_eq_of rfl _ (index.val / 8) hbi, hk,
      packs_get hp _ hlt]
  have hk8 : k.val < 8 := by rw [hk]; omega
  cases value
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨ i3, hi3 ⟩
    step with alloc.vec.Vec.index_mut_usize_spec x.bytes bi hbl as ⟨ i5, back, hi5, hback ⟩
    simp only [hold, hback]
    refine ⟨trivial, canon_set x.bytes _ hp _ h bi hbi false _ fun o ho => ?_⟩
    rw [and_not_shl_testBit _ _ _ _ hk8 ho hi3, hi5, getElem_eq_of rfl _ (index.val / 8) hbi, hk]
  · simp only [↓reduceIte]
    step as ⟨ i3, hi3 ⟩
    step with alloc.vec.Vec.index_mut_usize_spec x.bytes bi hbl as ⟨ i5, back, hi5, hback ⟩
    simp only [hold, hback]
    refine ⟨trivial, canon_set x.bytes _ hp _ h bi hbi true _ fun o ho => ?_⟩
    rw [or_shl_testBit _ _ _ _ hk8 hi3, hi5, getElem_eq_of rfl _ (index.val / 8) hbi, hk]

/-- **`ProgressiveBitlist::push`**: appends `value`, in canonical bytes. Requires
`len < usize::MAX`, enforced by `assert!(self.len < usize::MAX)` before incrementing `len`. -/
theorem ProgressiveBitlist.push.spec (x : libssz_types.progressive_bitlist.ProgressiveBitlist)
    (value : Bool) (hc : Canon (bytes x.bytes.val) x.len.val) (hmax : x.len.val < Usize.max) :
    libssz_types.progressive_bitlist.ProgressiveBitlist.push x value ⦃ y =>
      y.len.val = x.len.val + 1 ∧ Canon (bytes y.bytes.val) y.len.val ∧
        unpackBits (bytes y.bytes.val) y.len.val =
          (unpackBits (bytes x.bytes.val) x.len.val).push value ⦄ := by
  have hp := hc.packs
  unfold libssz_types.progressive_bitlist.ProgressiveBitlist.push
  simp only [libssz_types.smallvec.SmallVec.len, libssz_types.smallvec.SmallVec.push,
    libssz_types.smallvec.SmallVec.Insts.CoreOpsIndexIndexMut.index_mut]
  step
  step as ⟨ bi, hbi ⟩
  step as ⟨ k, hk ⟩
  have hsize : (unpackBits (bytes x.bytes.val) x.len.val).size = x.len.val := unpackBits_size ..
  have hq := packs_push_false hp
  rw [hsize] at hq
  have hblen : x.bytes.val.length = (x.len.val + 7) / 8 := by rw [hp.1, hsize]
  apply WP.spec_bind (Pₘ := fun sv : alloc.vec.Vec Std.U8 => sv.val =
      if x.bytes.val.length ≤ x.len.val / 8 then x.bytes.val ++ [0#u8] else x.bytes.val)
  · split_ifs with hb hb' hb'
    · exact alloc.vec.Vec.push_spec _ _ (by scalar_tac)
    · exfalso; simp only [alloc.vec.Vec.len] at hb; scalar_tac
    · exfalso; simp only [alloc.vec.Vec.len] at hb; scalar_tac
    · simp only [WP.spec_ok]
  intro sv hsv
  rw [← hsv] at hq
  have hpush : ∀ (c : Array Bool) (n : Nat) (hn : c.size = n) (h : n < (c.push false).size),
      (c.push false).set n value h = c.push value := by
    intro c n hn _; subst hn; apply Array.ext <;> simp [Array.getElem_set, Array.getElem_push]
    intro i hi; split_ifs <;> first | rfl | omega
  have hqi := (packs_iff _ _).mp hq
  simp only [Array.size_push, hsize] at hqi
  cases value
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    step as ⟨ len1, hlen1 ⟩
    refine ⟨hlen1, by rw [hlen1]; exact hqi.1, by rw [hlen1]; exact hqi.2⟩
  · simp only [↓reduceIte]
    step as ⟨ i1, hi1 ⟩
    have hbl : bi.val < sv.length := by
      simp only [alloc.vec.Vec.length]; rw [hq.1, hbi]; simp; omega
    apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec sv bi hbl)
    rintro ⟨ i2, back ⟩ ⟨ hi2, hback ⟩
    simp only [lift, bind_ok]
    step as ⟨ len1, hlen1 ⟩
    have hk8 : k.val < 8 := by rw [hk]; omega
    have hsp : Packs sv.val (unpackBits (bytes sv.val) (x.len.val + 1)) := by rw [hqi.2]; exact hq
    have hcs := canon_set sv _ hsp x.len.val (by omega) bi hbi true (i2 ||| i1) fun o ho => by
      rw [or_shl_testBit _ _ _ _ hk8 hi1, hi2, getElem_eq_of rfl _ (x.len.val / 8) hbi, hk]
    simp only [hback]
    refine ⟨hlen1, by simp only [hlen1]; exact hcs.1, ?_⟩
    rw [hlen1, hcs.2]
    simp only [hqi.2]
    exact hpush _ _ hsize _

/-- **A bitlist of `usize::MAX` bits fails to push**, whatever its bytes (a panic in Rust): the
assertion stops the length from overflowing. -/
theorem ProgressiveBitlist.push.fails_of_max
    (x : libssz_types.progressive_bitlist.ProgressiveBitlist) (value : Bool)
    (hmax : x.len.val = Usize.max) :
    libssz_types.progressive_bitlist.ProgressiveBitlist.push x value = fail .assertionFailure := by
  unfold libssz_types.progressive_bitlist.ProgressiveBitlist.push
  have hge : ¬ x.len < core.num.Usize.MAX := by
    have : core.num.Usize.MAX.val = Usize.max := rfl
    scalar_tac
  simp [massert, hge]

/-! ## A bitlist from `Vec<bool>` -/

/-- The first `i` bits of `l`, then zeros up to the length of `l`. -/
def prefixBits (l : List Bool) (i : Nat) : Array Bool :=
  (Array.range l.length).map fun p => if p < i then l[p]?.getD false else false

theorem prefixBits_zero (l : List Bool) :
    prefixBits l 0 = Array.replicate l.length false := by
  apply Array.ext <;> simp [prefixBits]

theorem prefixBits_length (l : List Bool) : prefixBits l l.length = l.toArray := by
  apply Array.ext
  · simp [prefixBits]
  · intro p h1 h2
    simp only [prefixBits, Array.size_map, Array.size_range] at h1
    simp [prefixBits, h1]

theorem prefixBits_set (l : List Bool) (i : Nat) (hi : i < l.length) (h) :
    (prefixBits l i).set i (l[i]'hi) h = prefixBits l (i + 1) := by
  apply Array.ext
  · simp [prefixBits]
  · intro p h1 h2
    simp only [prefixBits, Array.size_map, Array.size_range] at h2
    simp only [prefixBits, Array.getElem_set, Array.getElem_map, Array.getElem_range]
    by_cases e : i = p
    · subst e; simp [List.getElem?_eq_getElem hi]
    · simp only [e, ↓reduceIte]
      by_cases hp : p < i
      · simp [hp, show p < i + 1 by omega]
      · simp [hp, show ¬ p < i + 1 by omega]

/-- The loop of `TryFrom<Vec<bool>>`: sets the remaining bits one at a time. -/
theorem SszBitlist.try_from_loop.spec {N : Std.Usize} (s : Slice Bool) :
    ∀ (n : Nat) (c : Std.Usize) (bl : libssz_types.bitlist.SszBitlist N), n = s.length - c.val →
      c.val ≤ s.length → bl.len.val = s.length → Canon (bytes bl.bytes.val) bl.len.val →
      unpackBits (bytes bl.bytes.val) bl.len.val = prefixBits s.val c.val →
      libssz_types.bitlist.SszBitlist.Insts.CoreConvertTryFromVecBoolTypeError.try_from_loop
        ⟨⟨s, c.val⟩, c⟩ bl ⦃ r =>
        r.len = bl.len ∧ Canon (bytes r.bytes.val) r.len.val ∧
          unpackBits (bytes r.bytes.val) r.len.val = s.val.toArray ⦄ := by
  intro n
  induction n with
  | zero =>
    intro c bl hn hc hl hcan hu
    have hc2 : ¬ c.val < s.len.val := by scalar_tac
    have hnext :
        core.slice.iter.IteratorSliceIter.next ⟨s, c.val⟩ = ok (none, ⟨s, c.val⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next; split
      · contradiction
      · rfl
    rw [libssz_types.bitlist.SszBitlist.Insts.CoreConvertTryFromVecBoolTypeError.try_from_loop]
    apply WP.spec_bind (core.iter.adapters.enumerate.IteratorEnumerate.next_none_spec _ _
      ⟨s, c.val⟩ (by simp [hnext]))
    rintro ⟨ o, it ⟩ ⟨ ho, _, _ ⟩
    subst ho
    show (ok bl : Result _) ⦃ r => r.len = bl.len ∧ Canon (bytes r.bytes.val) r.len.val ∧
      unpackBits (bytes r.bytes.val) r.len.val = s.val.toArray ⦄
    simp only [WP.spec_ok]
    refine ⟨trivial, hcan, ?_⟩
    rw [hu, show c.val = s.val.length by scalar_tac, prefixBits_length]
  | succ n ih =>
    intro c bl hn hc hl hcan hu
    have hc' : c.val < s.length := by omega
    have hc2 : c.val < s.len.val := by scalar_tac
    have hnext : core.slice.iter.IteratorSliceIter.next ⟨s, c.val⟩ =
        ok (some (s.val[c.val]'hc'), ⟨s, c.val + 1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next; split
      · rfl
      · contradiction
    rw [libssz_types.bitlist.SszBitlist.Insts.CoreConvertTryFromVecBoolTypeError.try_from_loop]
    apply WP.spec_bind (core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec _ _
      (s.val[c.val]'hc') ⟨s, c.val + 1⟩
      (by simp [hnext])
      (by scalar_tac))
    rintro ⟨ o, it ⟩ ⟨ ho, hit, hcnt ⟩
    simp only [ho]
    apply WP.spec_bind (SszBitlist.set.spec bl c _ hcan)
    intro p hp
    have hcl : c.val < bl.len.val := by omega
    simp only [hcl, ↓reduceDIte] at hp
    obtain ⟨_, hlen, hcan', hu'⟩ := hp
    obtain ⟨ it', cnt ⟩ := it
    simp only at hit hcnt
    subst hit
    have := ih cnt p.2 (by omega) (by omega) (by rw [hlen]; exact hl) (by rw [hlen]; exact hcan')
      (by rw [hlen, hcnt, hu']; simp only [hu]; exact prefixBits_set _ _ _ _)
    rw [hcnt] at this
    apply WP.spec_mono this
    rintro r ⟨ h1, h2, h3 ⟩
    exact ⟨h1.trans hlen, h2, h3⟩

/-- **`SszBitlist::try_from(Vec<bool>)`**: the same bits and `BlInv` if there are at most `N`,
otherwise `OverCapacity { max: N, got: len }`. -/
theorem SszBitlist.try_from.spec (N : Std.Usize) (v : alloc.vec.Vec Bool) :
    libssz_types.bitlist.SszBitlist.Insts.CoreConvertTryFromVecBoolTypeError.try_from N v ⦃ r =>
      match r with
      | .Ok x => x.len.val = v.length ∧ BlInv x ∧
          unpackBits (bytes x.bytes.val) x.len.val = v.val.toArray
      | .Err e => N.val < v.length ∧ e = .OverCapacity N (alloc.vec.Vec.len v) ⦄ := by
  unfold libssz_types.bitlist.SszBitlist.Insts.CoreConvertTryFromVecBoolTypeError.try_from
  apply WP.spec_bind (SszBitlist.with_length.spec N _)
  intro r hr
  cases r with
  | Err e =>
    obtain ⟨h1, h2⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp
    exact ⟨by simpa using h1, h2⟩
  | Ok x =>
    obtain ⟨h1, h2, h3⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.slice.Slice.iter]
    step as ⟨ it, hit1, hit2 ⟩
    obtain ⟨ it', c ⟩ := it
    simp only at hit1 hit2
    subst hit1 hit2
    have hd : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
    have hl : x.len.val = (alloc.vec.Vec.deref v).length := by
      rw [h1]; simp [Slice.length, hd]
    apply WP.spec_bind (SszBitlist.try_from_loop.spec (alloc.vec.Vec.deref v) _ 0#usize x rfl
      (by simp) hl h2.1 (by rw [h3, hd, show (0#usize).val = 0 from rfl, prefixBits_zero]; simp))
    rintro r ⟨ hr1, hr2, hr3 ⟩
    simp only [WP.spec_ok]
    refine ⟨by rw [hr1, h1]; simp, ⟨hr2, by rw [hr1]; exact h2.2⟩, by rw [hr3, hd]⟩

/-! ## Lists and vectors -/

/-- **`SszList::push`** below the limit: appends the item, and the list holds at most `N` items. -/
theorem SszList.push.spec_ok {T : Type} {N : Std.Usize} (l : libssz_types.list.SszList T N)
    (x : T) (hlt : l.length < N.val) :
    libssz_types.list.SszList.push l x ⦃ p =>
      p.1 = .Ok () ∧ p.2.val = l.val ++ [x] ∧ p.2.length ≤ N.val ⦄ := by
  unfold libssz_types.list.SszList.push
  simp only [alloc.vec.Vec.len]
  split_ifs with h
  · exfalso; scalar_tac
  · step as ⟨ v, hv ⟩
    refine ⟨hv, ?_⟩
    simp only [alloc.vec.Vec.length, hv, List.length_append, List.length_singleton] at hlt ⊢
    omega

/-- **`SszList::push`** at the limit: returns `OverCapacity { max: N, got: len + 1 }` and leaves
the list as it is. Computing `len + 1` needs `len < usize::MAX`, which only a list of
zero-sized items can break. -/
theorem SszList.push.spec_full {T : Type} {N : Std.Usize} (l : libssz_types.list.SszList T N)
    (x : T) (hge : N.val ≤ l.length) (hmax : l.length < Usize.max) :
    libssz_types.list.SszList.push l x ⦃ p =>
      ∃ got : Std.Usize, got.val = l.length + 1 ∧
        p.1 = .Err (.OverCapacity N got) ∧ p.2 = l ⦄ := by
  unfold libssz_types.list.SszList.push
  simp only [alloc.vec.Vec.len]
  split_ifs with h
  · step as ⟨ got, hgot ⟩
    exact ⟨got, by simpa using hgot, rfl⟩
  · exfalso; scalar_tac

/-- **`SszList::try_from(Vec<T>)`**: the same items if there are at most `N`, otherwise
`OverCapacity { max: N, got: len }`. -/
theorem SszList.try_from.spec {T : Type} (N : Std.Usize) (v : alloc.vec.Vec T) :
    libssz_types.list.SszList.Insts.CoreConvertTryFromVecTypeError.try_from N v ⦃ r =>
      match r with
      | .Ok l => l.val = v.val ∧ l.length ≤ N.val
      | .Err e => N.val < v.length ∧ ∃ got : Std.Usize, got.val = v.length ∧
          e = .OverCapacity N got ⦄ := by
  unfold libssz_types.list.SszList.Insts.CoreConvertTryFromVecTypeError.try_from
  simp only [alloc.vec.Vec.len]
  split_ifs with h
  · simp only [WP.spec_ok]
    exact ⟨by scalar_tac, _, by simp, rfl⟩
  · simp only [WP.spec_ok]
    exact ⟨trivial, by scalar_tac⟩

/-- **`SszVector::try_from(Vec<T>)`**: the same items if there are exactly `N`, otherwise
`InvalidLength { expected: N, got: len }`. -/
theorem SszVector.try_from.spec {T : Type} (N : Std.Usize) (v : alloc.vec.Vec T) :
    libssz_types.vector.SszVector.Insts.CoreConvertTryFromVecTypeError.try_from N v ⦃ r =>
      match r with
      | .Ok l => l.val = v.val ∧ l.length = N.val
      | .Err e => v.length ≠ N.val ∧ ∃ got : Std.Usize, got.val = v.length ∧
          e = .InvalidLength N got ⦄ := by
  unfold libssz_types.vector.SszVector.Insts.CoreConvertTryFromVecTypeError.try_from
  simp only [alloc.vec.Vec.len]
  split_ifs with h
  · simp only [WP.spec_ok]
    refine ⟨?_, _, by simp, rfl⟩
    intro e
    simp only [bne_iff_ne, ne_eq] at h
    exact h (UScalar.eq_of_val_eq (by simpa using e))
  · simp only [WP.spec_ok]
    refine ⟨trivial, ?_⟩
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
    simpa using congrArg UScalar.val h

end Libssz.SszTypes
