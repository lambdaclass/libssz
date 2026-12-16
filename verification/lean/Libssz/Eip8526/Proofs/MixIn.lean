module
public import Libssz.Eip8526.Proofs.Pack
@[expose] public section

/-!
# EIP-8526 mix-ins: lengths, selectors and `active_fields`

Each mix-in hashes a 40-byte word as the right sibling of the root, with `shake256_pair_40`
(EthLib's `combine40`, through `Libssz.Eip8526.shake256_pair_40.spec`):

* `length_word_40` is EthLib's `lengthWord40`: the count in 32 little-endian bytes, then 8 zero
  bytes. Every `usize` is below `2^256`, so it never fails.
* `selector_word_40` is `selectorWord40`: a `CompatibleUnion` selector in `1..=127` (EIP-8016),
  otherwise `InvalidSelector`, where EthLib also refuses it.
* `union_selector_word_40` is `unionSelectorWord40`: a `Union` selector up to 127, otherwise
  `InvalidUnionSelector`, where EthLib also refuses it.
* `active_fields_word_40` is `activeFieldsWord40`: bit `i` of the word is entry `i`. Rust refuses
  an empty configuration and one that ends with `false` (`InvalidActiveFields`), which would hash
  as another configuration (EIP-7495); EthLib's word function only refuses more than 256
  entries. So the two agree on every legal configuration, and Rust refuses the others.
-/

open Aeneas Aeneas.Std Result
open libssz_eip8526
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Eip8526

private theorem hash_pair_spec40 (l r : Node) :
    merkle8526.hash_pair l r ⦃ o =>
      bytes o.val = Eip8526.combine40 (bytes l.val) (bytes r.val) ⦄ := by
  unfold merkle8526.hash_pair
  exact shake256_pair_40.spec l r

private theorem zero_node_val' : merkle8526.ZERO_NODE_40.val = List.replicate 40 0#u8 := by
  unfold merkle8526.ZERO_NODE_40
  simp [Std.Array.repeat_val]

private theorem usize_lt' (x : Std.Usize) : x.val < 2 ^ 64 := by
  have h := x.hBounds
  rcases System.Platform.numBits_eq with h64 | h64 <;>
    simp only [UScalarTy.numBits, h64] at h <;> omega

/-- An integer that fits in `k` bytes, written in `k + m`: the `k` bytes and `m` zeros. -/
private theorem uintBytes_add_zeros (k m v : Nat) (hv : v < 256 ^ k) :
    uintBytes (k + m) v = uintBytes k v ++ ⟨Array.replicate m 0⟩ := by
  induction k generalizing v with
  | zero =>
    have : v = 0 := by simpa using hv
    subst this
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.zero_add] at ih ⊢
      rw [uintBytes_succ, ih, uintBytes_zero]
      simp [Array.replicate_succ']
  | succ k ih =>
    rw [Nat.add_right_comm, uintBytes_succ, uintBytes_succ, ih (v / 256) (by
      rw [Nat.pow_succ] at hv; omega), ByteArray.append_assoc]

private theorem zeros_append (a b : Nat) :
    (⟨Array.replicate a 0⟩ : Bytes) ++ ⟨Array.replicate b 0⟩ = ⟨Array.replicate (a + b) 0⟩ := by
  apply ByteArray.ext
  simp [Array.replicate_append_replicate]

/-- The 40-byte word of a count below `2^64`: its 32-byte little-endian `uint256`, then 8 zero
bytes, as EthLib writes it. -/
private theorem lengthWord40_eq (n : Nat) (hn : n < 2 ^ 64) :
    Eip8526.lengthWord40 n = .ok (uintBytes 8 n ++ ⟨Array.replicate 32 0⟩) := by
  have h256 : ¬ (2 ^ bitsPerChunk ≤ n) := by
    simp only [bitsPerChunk, bytesPerChunk]; omega
  simp only [Eip8526.lengthWord40, lengthWord, h256, ↓reduceIte, Functor.map, Except.map]
  show Except.ok (Eip8526.extendWord40 (uintBytes bytesPerChunk n)) = _
  rw [Eip8526.extendWord40, show bytesPerChunk = 8 + 24 from rfl,
    uintBytes_add_zeros 8 24 n (by simpa using hn), ByteArray.append_assoc, zeros_append]

/-! ## Lengths -/

private theorem length_word_40_loop.spec (node : Node) (le : Std.Array Std.U8 8#usize)
    (i : Std.Usize) (hi : i.val ≤ 8) :
    merkle8526.length_word_40_loop node le i ⦃ r =>
      ∀ k < 40, r.val[k]? = if i.val ≤ k ∧ k < 8 then le.val[k]? else node.val[k]? ⦄ := by
  unfold merkle8526.length_word_40_loop
  spec_split
  · step as ⟨ x, hx ⟩
    step as ⟨ a, ha ⟩
    step as ⟨ i1, hi1 ⟩
    apply WP.spec_mono (length_word_40_loop.spec a le i1 (by scalar_tac))
    intro r hr k hk
    rw [hr k hk, ha, Std.Array.set_val_eq]
    by_cases hki : k = i.val
    · subst hki
      rw [List.getElem?_set_self (by scalar_tac), hx, List.getElem?_eq_getElem (by scalar_tac)]
      have : i.val < 8 := by scalar_tac
      simp [this]
    · rw [List.getElem?_set_ne (by omega)]
      split <;> split <;> first | rfl | (exfalso; omega)
  · simp only [WP.spec_ok]
    intro k hk
    split
    · exfalso; scalar_tac
    · rfl
termination_by 8 - i.val
decreasing_by scalar_decr_tac

/-- **`length_word_40` is EthLib's `lengthWord40`**: the count in 32 little-endian bytes, then 8
zero bytes. -/
@[step]
theorem merkle8526.length_word_40.spec (length : Std.Usize) :
    merkle8526.length_word_40 length ⦃ w =>
      Eip8526.lengthWord40 length.val = .ok (bytes w.val) ⦄ := by
  unfold merkle8526.length_word_40
  have hlt := usize_lt' length
  have hcast : (UScalar.cast UScalarTy.U64 length).val = length.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  simp only [lift, bind_ok]
  step with length_word_40_loop.spec merkle8526.ZERO_NODE_40
    (core.num.U64.to_le_bytes (UScalar.cast UScalarTy.U64 length)) 0#usize (by decide)
    as ⟨ w, hw ⟩
  have hle := core.num.U64.to_le_bytes.step_spec (UScalar.cast UScalarTy.U64 length)
  simp only [lift, WP.spec_ok] at hle
  have hlel : (core.num.U64.to_le_bytes (UScalar.cast UScalarTy.U64 length)).val.length = 8 := by
    simp
  have hwv : w.val = (core.num.U64.to_le_bytes (UScalar.cast UScalarTy.U64 length)).val ++
      List.replicate 32 0#u8 := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < 40
    · rw [hw k hk, zero_node_val']
      by_cases hk8 : k < 8
      · rw [ite_eq_left ⟨ Nat.zero_le _, hk8 ⟩, List.getElem?_append_left (by omega)]
      · rw [ite_eq_right (by omega), List.getElem?_append_right (by omega), hlel,
          List.getElem?_replicate, ite_eq_left (by omega), List.getElem?_replicate,
          ite_eq_left (by omega)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  rw [lengthWord40_eq _ hlt, hwv, Libssz.Proofs.bytes_append, bytes_replicate_zero, hle,
    Libssz.Proofs.bytes_toLEBytes 8 _ (by rfl)]
  rw [show (U64.bv (UScalar.cast UScalarTy.U64 length)).toNat = length.val from hcast]

/-- **`mix_in_length_40` is EthLib's `mixInLength40`**: `combine40` of the root and the length
word. -/
@[step]
theorem merkle8526.mix_in_length_40.spec (root : Node) (length : Std.Usize) :
    merkle8526.mix_in_length_40 root length ⦃ out =>
      Eip8526.mixInLength40 (bytes root.val) length.val = .ok (bytes out.val) ⦄ := by
  unfold merkle8526.mix_in_length_40
  step with merkle8526.length_word_40.spec length as ⟨ w, hw ⟩
  step with hash_pair_spec40 root w as ⟨ o, ho ⟩
  rw [ho]
  simp [Eip8526.mixInLength40, Eip8526.checkChunk40, Eip8526.mixIn40, hw,
    Eip8526.bytesPerChunk40]
  rfl

/-! ## Selectors -/

/-- A one-byte value in the first byte of a zero node, as EthLib's 40-byte word of it. -/
private theorem byteWord_bytes (b : Std.U8) :
    bytes (b :: List.replicate 39 0#u8) = Eip8526.extendWord40 (uintBytes bytesPerChunk b.val) := by
  have hb : b.val < 256 := by scalar_tac
  rw [Eip8526.extendWord40, show bytesPerChunk = 1 + 31 from rfl,
    uintBytes_add_zeros 1 31 _ (by simpa using hb), uintBytes_succ, uintBytes_zero,
    ByteArray.append_assoc, ByteArray.append_assoc, zeros_append]
  apply ByteArray.ext
  simp [bytes, Libssz.Proofs.byte, Nat.mod_eq_of_lt hb]
  have e : (b.val : Nat) = (UInt8.ofBitVec b.bv).toNat := rfl
  rw [e, UInt8.ofNat_toNat]

private theorem set_zero_node (b : Std.U8) :
    (Std.Array.set merkle8526.ZERO_NODE_40 0#usize b).val = b :: List.replicate 39 0#u8 := by
  rw [Std.Array.set_val_eq, zero_node_val']
  rfl

/-- **`selector_word_40` is EthLib's `selectorWord40`**: a `CompatibleUnion` selector in
`1..=127`, in the first byte of a zero node; `InvalidSelector` otherwise. -/
theorem merkle8526.selector_word_40.spec (selector : Std.U8) :
    merkle8526.selector_word_40 selector ⦃ r =>
      if selector.val = 0 ∨ 127 < selector.val then r = .Err .InvalidSelector
      else ∃ w, r = .Ok w ∧ Eip8526.selectorWord40 selector.val = .ok (bytes w.val) ⦄ := by
  unfold merkle8526.selector_word_40
  split
  · rename_i h0
    simp only [WP.spec_ok]
    rw [ite_eq_left (Or.inl (by rw [h0]; rfl))]
    trivial
  · rename_i h0
    split
    · rename_i hgt
      simp only [WP.spec_ok]
      rw [ite_eq_left (Or.inr (by scalar_tac))]
      trivial
    · rename_i hgt
      have hne : selector.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simp [h]))
      have hle : selector.val ≤ 127 := by scalar_tac
      step as ⟨ node, hnode ⟩
      rw [ite_eq_right (by omega)]
      refine ⟨ node, rfl, ?_ ⟩
      have hcs : checkSelector selector.val = .ok () := by
        simp [checkSelector, minSelector, maxSelector]; omega
      have hlw : lengthWord selector.val = .ok (uintBytes bytesPerChunk selector.val) := by
        have h256 : ¬ (2 ^ bitsPerChunk ≤ selector.val) := by
          simp only [bitsPerChunk, bytesPerChunk]; omega
        simp [lengthWord, h256]; rfl
      rw [hnode, set_zero_node, byteWord_bytes]
      simp [Eip8526.selectorWord40, selectorWord, hcs, hlw, Functor.map, Except.map]
      rfl

/-- **`mix_in_selector_40` is EthLib's `mixInSelector40`** (EIP-8016): `combine40` of the root
and the selector word. `InvalidSelector` exactly for a selector outside `1..=127`, which EthLib
refuses too. -/
@[step]
theorem merkle8526.mix_in_selector_40.spec (root : Node) (selector : Std.U8) :
    merkle8526.mix_in_selector_40 root selector ⦃ r =>
      Agrees40 r (Eip8526.mixInSelector40 (bytes root.val) selector.val) ∧
      ∀ e, r = .Err e ↔ (e = .InvalidSelector ∧ (selector.val = 0 ∨ 127 < selector.val)) ⦄ := by
  unfold merkle8526.mix_in_selector_40
  by_cases hbad : selector.val = 0 ∨ 127 < selector.val
  · step with merkle8526.selector_word_40.spec selector as ⟨ r, hr ⟩
    rw [ite_eq_left hbad] at hr
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    have hcs : ∃ e, checkSelector selector.val = .error e := by
      simp only [checkSelector, minSelector, maxSelector]
      rw [ite_eq_right (by omega)]; exact ⟨ _, rfl ⟩
    obtain ⟨ e, he ⟩ := hcs
    refine ⟨ ?_, fun e' => ⟨ fun h => ⟨ (by cases h; rfl), hbad ⟩, fun h => (by rw [h.1]) ⟩ ⟩
    refine ⟨ e, ?_ ⟩
    simp [Eip8526.mixInSelector40, Eip8526.checkChunk40, Eip8526.bytesPerChunk40,
      Eip8526.selectorWord40, selectorWord, he, Functor.map, Except.map]
    rfl
  · step with merkle8526.selector_word_40.spec selector as ⟨ r, hr ⟩
    rw [ite_eq_right hbad] at hr
    obtain ⟨ w, rfl, hw ⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with hash_pair_spec40 root w as ⟨ o, ho ⟩
    refine ⟨ ?_, fun e => ⟨ fun h => (by cases h), fun h => absurd h.2 hbad ⟩ ⟩
    show Eip8526.mixInSelector40 (bytes root.val) selector.val = .ok (bytes o.val)
    rw [ho]
    simp [Eip8526.mixInSelector40, Eip8526.checkChunk40, Eip8526.bytesPerChunk40, hw,
      Eip8526.mixIn40]
    rfl

/-- **`union_selector_word_40` is EthLib's `unionSelectorWord40`**: a `Union` selector up to
127, in the first byte of a zero node; `InvalidUnionSelector` above. -/
theorem merkle8526.union_selector_word_40.spec (selector : Std.U8) :
    merkle8526.union_selector_word_40 selector ⦃ r =>
      if 127 < selector.val then r = .Err .InvalidUnionSelector
      else ∃ w, r = .Ok w ∧ Eip8526.unionSelectorWord40 selector.val = .ok (bytes w.val) ⦄ := by
  unfold merkle8526.union_selector_word_40
  split
  · rename_i hgt
    simp only [WP.spec_ok]
    rw [ite_eq_left (by scalar_tac)]
    trivial
  · rename_i hgt
    have hle : selector.val ≤ 127 := by scalar_tac
    step as ⟨ node, hnode ⟩
    rw [ite_eq_right (by omega)]
    refine ⟨ node, rfl, ?_ ⟩
    have hlw : Eip8526.lengthWord40 selector.val =
        .ok (Eip8526.extendWord40 (uintBytes bytesPerChunk selector.val)) := by
      have h256 : ¬ (2 ^ bitsPerChunk ≤ selector.val) := by
        simp only [bitsPerChunk, bytesPerChunk]; omega
      simp [Eip8526.lengthWord40, lengthWord, h256, Functor.map, Except.map]; rfl
    rw [hnode, set_zero_node, byteWord_bytes]
    simp only [Eip8526.unionSelectorWord40, maxSelector, show ¬ (127 < selector.val) by omega,
      ↓reduceIte]
    exact hlw

/-- **`mix_in_union_selector_40` is EthLib's `mixInUnionSelector40`**: `combine40` of the root
and the selector word. `InvalidUnionSelector` exactly for a selector above 127, which EthLib
refuses too. -/
@[step]
theorem merkle8526.mix_in_union_selector_40.spec (root : Node) (selector : Std.U8) :
    merkle8526.mix_in_union_selector_40 root selector ⦃ r =>
      Agrees40 r (Eip8526.mixInUnionSelector40 (bytes root.val) selector.val) ∧
      ∀ e, r = .Err e ↔ (e = .InvalidUnionSelector ∧ 127 < selector.val) ⦄ := by
  unfold merkle8526.mix_in_union_selector_40
  by_cases hbad : 127 < selector.val
  · step with merkle8526.union_selector_word_40.spec selector as ⟨ r, hr ⟩
    rw [ite_eq_left hbad] at hr
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    refine ⟨ ?_, fun e' => ⟨ fun h => ⟨ (by cases h; rfl), hbad ⟩, fun h => (by rw [h.1]) ⟩ ⟩
    simp [Eip8526.mixInUnionSelector40, Eip8526.checkChunk40, Eip8526.bytesPerChunk40,
      Eip8526.unionSelectorWord40, maxSelector, hbad]
    exact ⟨ _, rfl ⟩
  · step with merkle8526.union_selector_word_40.spec selector as ⟨ r, hr ⟩
    rw [ite_eq_right hbad] at hr
    obtain ⟨ w, rfl, hw ⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with hash_pair_spec40 root w as ⟨ o, ho ⟩
    refine ⟨ ?_, fun e => ⟨ fun h => (by cases h), fun h => absurd h.2 hbad ⟩ ⟩
    show Eip8526.mixInUnionSelector40 (bytes root.val) selector.val = .ok (bytes o.val)
    rw [ho]
    simp [Eip8526.mixInUnionSelector40, Eip8526.checkChunk40, Eip8526.bytesPerChunk40, hw,
      Eip8526.mixIn40]
    rfl

/-! ## `active_fields` -/

private theorem active_loop.spec (active : Slice Bool) (node : Node) (i : Std.Usize)
    (hlen : active.length ≤ 256) (hi : i.val ≤ active.length) :
    merkle8526.active_fields_word_40_loop active node i ⦃ r =>
      ∀ b < 40, ∀ o < 8, (r.val[b]!).val.testBit o =
        ((node.val[b]!).val.testBit o ||
          (decide (i.val ≤ 8 * b + o) && active.val[8 * b + o]?.getD false)) ⦄ := by
  unfold merkle8526.active_fields_word_40_loop
  dsimp only
  spec_split
  · rename_i hlt
    have hil : i.val < active.length := by scalar_tac
    step as ⟨ x, hx ⟩
    split
    · rename_i hxt
      step as ⟨ i2, hi2 ⟩
      have hi28 : i2.val < 8 := by rw [hi2]; exact Nat.mod_lt _ (by decide)
      step with U8.ShiftLeft_spec 1#u8 i2 hi28 as ⟨ i3, hi3, _ ⟩
      have hi3v : i3.val = 2 ^ i2.val := by
        rw [hi3, Nat.one_shiftLeft, U8.size_def]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by rw [U8.numBits_def]; exact hi28))
      step as ⟨ i4, hi4 ⟩
      have hi440 : i4.val < 40 := by rw [hi4]; omega
      step as ⟨ i5, hi5 ⟩
      step as ⟨ i6, hi6, _ ⟩
      step as ⟨ node1, hnode1 ⟩
      step as ⟨ j, hj ⟩
      apply WP.spec_mono (active_loop.spec active node1 j hlen (by scalar_tac))
      intro r hr b hb o ho
      rw [hr b hb o ho]
      have hn1 : (node1.val[b]!) = if i4.val = b then i6 else node.val[b]! := by
        rw [hnode1, Std.Array.set_val_eq, getElem!_pos _ _ (by simp; omega),
          getElem!_pos _ _ (by simp; omega)]
        simp only [List.getElem_set]
      rw [hn1]
      have hdm := Nat.div_add_mod i.val 8
      by_cases hb4 : i4.val = b
      · rw [ite_eq_left hb4, hi6, UScalar.val_or, Nat.testBit_or, hi3v, Nat.testBit_two_pow, hi5]
        rw [getElem!_pos _ _ (by simp; omega)]
        subst hb4
        by_cases hoi : i2.val = o
        · have he : 8 * i4.val + o = i.val := by rw [hi4, ← hoi, hi2]; omega
          rw [he, List.getElem?_eq_getElem hil]
          have hxa : active.val[i.val] = true := by rw [← hx]; exact hxt
          simp [hoi, hxa]
        · have hne : 8 * i4.val + o ≠ i.val := by rw [hi4]; rw [hi2] at hoi; omega
          have hd : decide (j.val ≤ 8 * i4.val + o) = decide (i.val ≤ 8 * i4.val + o) := by
            simp only [hj, decide_eq_decide]; omega
          simp [hoi, hd]
      · rw [ite_eq_right hb4]
        have hne : 8 * b + o ≠ i.val := by rw [hi4] at hb4; omega
        have hd : decide (j.val ≤ 8 * b + o) = decide (i.val ≤ 8 * b + o) := by
          simp only [hj, decide_eq_decide]; omega
        rw [hd]
    · rename_i hxf
      step as ⟨ j, hj ⟩
      apply WP.spec_mono (active_loop.spec active node j hlen (by scalar_tac))
      intro r hr b hb o ho
      rw [hr b hb o ho]
      by_cases hbo : 8 * b + o = i.val
      · have hxa : active.val[i.val] = false := by rw [← hx]; simpa using hxf
        rw [hbo, List.getElem?_eq_getElem hil, hxa]
        simp
      · have hd : decide (j.val ≤ 8 * b + o) = decide (i.val ≤ 8 * b + o) := by
          simp only [hj, decide_eq_decide]; omega
        rw [hd]
  · simp only [WP.spec_ok]
    intro b hb o ho
    by_cases hbi : i.val ≤ 8 * b + o
    · rw [List.getElem?_eq_none (by simp only [Slice.length] at *; scalar_tac)]
      simp
    · simp [hbi]
termination_by active.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- The word the loop builds from the zero node is EthLib's `packBits` of the entries, then 8
zero bytes. -/
private theorem activeWord_bytes (active : List Bool) (hlen : active.length ≤ 256) (w : Node)
    (hw : ∀ b < 40, ∀ o < 8, (w.val[b]!).val.testBit o = active[8 * b + o]?.getD false) :
    bytes w.val = Eip8526.extendWord40 (packBits active.toArray bytesPerChunk) := by
  apply ByteArray.ext_getElem
  · simp [Eip8526.extendWord40, packBits, bytesPerChunk]
  · intro b h1 h2
    have hb : b < 40 := by simpa using h1
    apply byte_eq_of_testBit40
    intro o ho
    have hl : ((bytes w.val)[b]'h1).toNat = (w.val[b]!).val := by
      rw [getElem!_pos _ _ (by simp; omega)]
      simp [bytes]
    rw [hl, hw b hb o ho]
    simp only [Eip8526.extendWord40]
    by_cases hb32 : b < 32
    · have hsz : b < (packBits active.toArray bytesPerChunk).size := by
        simp [packBits, bytesPerChunk]; exact hb32
      rw [ByteArray.getElem_append_left hsz, packBits_testBit40 _ _ _ _ (by
        simp [bytesPerChunk]; exact hb32) ho]
      simp [Nat.mul_comm b 8]
    · have hsz : (packBits active.toArray bytesPerChunk).size ≤ b := by
        simp [packBits, bytesPerChunk]; omega
      rw [ByteArray.getElem_append_right hsz]
      rw [List.getElem?_eq_none (by omega)]
      simp

/-- **`active_fields_word_40`**: `InvalidActiveFields` for an empty configuration, one of more
than 256 entries, or one that ends with `false`; otherwise EthLib's `activeFieldsWord40`, bit
`i` of the word being entry `i`. -/
theorem merkle8526.active_fields_word_40.spec (active : Slice Bool) :
    merkle8526.active_fields_word_40 active ⦃ r =>
      if active.val.length = 0 ∨ 256 < active.val.length ∨ active.val.getLast? = some false then
        r = .Err .InvalidActiveFields
      else ∃ w, r = .Ok w ∧ Eip8526.activeFieldsWord40 active.val = .ok (bytes w.val) ⦄ := by
  unfold merkle8526.active_fields_word_40
  step as ⟨ e, he ⟩
  split
  · rename_i het
    simp only [WP.spec_ok]
    rw [ite_eq_left (Or.inl (by simp_all [Slice.length]))]
    trivial
  · rename_i hef
    have hne : active.val.length ≠ 0 := by intro h; simp_all [Slice.length]
    split
    · rename_i hgt
      simp only [WP.spec_ok]
      rw [ite_eq_left (Or.inr (Or.inl (by scalar_tac)))]
      trivial
    · rename_i hle
      have hle' : active.val.length ≤ 256 := by scalar_tac
      step as ⟨ i2, hi2 ⟩
      step as ⟨ b1, hb1 ⟩
      have hlast : active.val.getLast? = some b1 := by
        rw [List.getLast?_eq_getElem?, hb1, List.getElem?_eq_getElem (by scalar_tac)]
        congr 2; scalar_tac
      split
      · rename_i hbt
        step with active_loop.spec active merkle8526.ZERO_NODE_40 0#usize
          (by simpa using hle') (by simp) as ⟨ w, hw ⟩
        have hcond : ¬ (active.val.length = 0 ∨ 256 < active.val.length ∨
            active.val.getLast? = some false) := by
          rw [hlast, hbt]; simp only [Option.some.injEq, Bool.true_eq_false, or_false]; omega
        rw [ite_eq_right hcond]
        refine ⟨ w, rfl, ?_ ⟩
        have hw' : ∀ b < 40, ∀ o < 8, (w.val[b]!).val.testBit o =
            active.val[8 * b + o]?.getD false := by
          intro b hb o ho
          rw [hw b hb o ho, zero_node_val', getElem!_pos _ _ (by simp; omega),
            List.getElem_replicate]
          simp
        rw [activeWord_bytes active.val hle' w hw']
        have h256 : ¬ (bitsPerChunk < active.val.length) := by
          simp only [bitsPerChunk, bytesPerChunk]; omega
        simp [Eip8526.activeFieldsWord40, activeFieldsWord, h256, Functor.map, Except.map]
        rfl
      · rename_i hbf
        simp only [WP.spec_ok]
        rw [ite_eq_left (Or.inr (Or.inr (by rw [hlast]; simpa using hbf)))]
        trivial

/-- **`mix_in_active_fields_40`** (EIP-7495): `InvalidActiveFields` for an empty configuration,
one of more than 256 entries, or one that ends with `false`; otherwise EthLib's
`mixInActiveFields40`, `combine40` of the root and the word. EthLib's function accepts the empty
and the trailing-`false` configurations, which Rust refuses because each hashes as another
configuration. -/
@[step]
theorem merkle8526.mix_in_active_fields_40.spec (root : Node) (active : Slice Bool) :
    merkle8526.mix_in_active_fields_40 root active ⦃ r =>
      if active.val.length = 0 ∨ 256 < active.val.length ∨ active.val.getLast? = some false then
        r = .Err .InvalidActiveFields
      else ∃ n, r = .Ok n ∧
        Eip8526.mixInActiveFields40 (bytes root.val) active.val = .ok (bytes n.val) ⦄ := by
  unfold merkle8526.mix_in_active_fields_40
  by_cases hbad : active.val.length = 0 ∨ 256 < active.val.length ∨
      active.val.getLast? = some false
  · step with merkle8526.active_fields_word_40.spec active as ⟨ r, hr ⟩
    rw [ite_eq_left hbad] at hr
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    rw [ite_eq_left hbad]
    trivial
  · step with merkle8526.active_fields_word_40.spec active as ⟨ r, hr ⟩
    rw [ite_eq_right hbad] at hr
    obtain ⟨ w, rfl, hw ⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with hash_pair_spec40 root w as ⟨ o, ho ⟩
    rw [ite_eq_right hbad]
    refine ⟨ o, rfl, ?_ ⟩
    rw [ho]
    simp [Eip8526.mixInActiveFields40, Eip8526.checkChunk40, Eip8526.bytesPerChunk40, hw,
      Eip8526.mixIn40]
    rfl

end Libssz.Eip8526
