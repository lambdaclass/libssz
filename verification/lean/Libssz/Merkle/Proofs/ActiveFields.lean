module
public import Libssz.Merkle.Proofs.Types
public import Libssz.SszTypes.Proofs.Bits
@[expose] public section

/-!
# `mix_in_active_fields` (EIP-7495)

`mix_in_active_fields(hasher, root, active_fields)` packs the bits of `active_fields` into one
node, the first bit lowest in the first byte, and hashes that node to the right of `root`.
That is EthLib's `mixIn root (activeFieldsWord active)`, for every legal configuration: at most
256 bits, the last one set. Any other configuration panics.

The model is the Aeneas translation after `scripts/patch_active_fields.py`, which writes the
check `active_fields.last() == Some(&true)` as the match it computes.
-/

open Aeneas Aeneas.Std Result
open libssz_merkle
open Libssz.Proofs (byte bytes)
open Libssz.SszTypes (packBits_testBit byte_eq_of_testBit one_shl_u8)
open EthLib.Serialization.Ssz

namespace Libssz.Merkle

/-- `s.iter().enumerate()` at item `i`, when there is one: `(i, s[i])`, one item further. -/
theorem enumerate_slice_next_some {T : Type} (s : Slice T) (i : Nat) (cnt : Std.Usize)
    (hcnt : cnt.val = i) (hi : i < s.length) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter T) ⟨⟨s, i⟩, cnt⟩ ⦃ o it =>
      o = some (cnt, s.val[i]'hi) ∧ it.iter = ⟨s, i + 1⟩ ∧ it.count.val = i + 1 ⦄ := by
  have h := core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec
    (core.iter.traits.iterator.IteratorSliceIter T) ⟨⟨s, i⟩, cnt⟩ (s.val[i]'hi) ⟨s, i + 1⟩
    (by
      simp only [core.slice.iter.IteratorSliceIter.next]
      rw [dite_eq_left_of_eq_true (by simpa using hi)]
      simp only [WP.spec_ok, and_true]
      rfl)
    (by have := s.property; simp only [Slice.length] at hi; scalar_tac)
  apply WP.spec_mono h
  rintro ⟨ o, it ⟩ ⟨ h1, h2, h3 ⟩
  exact ⟨ h1, h2, by rw [h3, hcnt] ⟩

/-- `s.iter().enumerate()` past the last item: `None`. -/
theorem enumerate_slice_next_none {T : Type} (s : Slice T) (i : Nat) (cnt : Std.Usize)
    (hi : s.length ≤ i) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter T) ⟨⟨s, i⟩, cnt⟩ ⦃ o _ => o = none ⦄ := by
  have h := core.iter.adapters.enumerate.IteratorEnumerate.next_none_spec
    (core.iter.traits.iterator.IteratorSliceIter T) ⟨⟨s, i⟩, cnt⟩ ⟨s, i⟩
    (by
      simp only [core.slice.iter.IteratorSliceIter.next]
      rw [dite_eq_right_of_eq_false (by have : s.length = s.val.length := rfl; simp; omega)]
      simp)
  apply WP.spec_mono h
  rintro ⟨ o, it ⟩ ⟨ h1, _, _ ⟩
  exact h1

/-- The loop of `mix_in_active_fields`, from bit `i`: if the bytes hold exactly the bits before
`i`, they end up holding all of them. -/
theorem mix_in_active_fields_loop.spec (s : Slice Bool) (i : Nat) (cnt : Std.Usize)
    (hcnt : cnt.val = i) (hi : i ≤ s.length) (B : alloc.vec.Vec Std.U8)
    (hB : B.length = (s.length + 7) / 8)
    (hinv : ∀ j (hj : j < B.length), ∀ o < 8,
      (B.val[j]'hj).val.testBit o = (decide (j * 8 + o < i) && (s.val[j * 8 + o]?.getD false))) :
    mix_in_active_fields_loop ⟨⟨s, i⟩, cnt⟩ B ⦃ R =>
      ∃ hR : R.length = (s.length + 7) / 8, ∀ j (hj : j < R.length), ∀ o < 8,
        (R.val[j]'hj).val.testBit o = (s.val[j * 8 + o]?.getD false) ⦄ := by
  unfold mix_in_active_fields_loop
  by_cases h : i < s.length
  · step with enumerate_slice_next_some s i cnt hcnt h as ⟨ o, it, ho, hit, hitc ⟩
    subst ho
    obtain ⟨ ⟨ s', i' ⟩, c ⟩ := it
    simp only [core.slice.iter.Iter.mk.injEq] at hit
    obtain ⟨ hs, hii ⟩ := hit
    rw [hs, hii]
    simp only at hitc
    have hiB : i / 8 < B.length := by rw [hB]; omega
    by_cases hb : s.val[i]'h = true
    · simp only [hb]
      change (do
        let i1 ← cnt % 8#usize
        let i2 ← 1#u8 <<< i1
        let i3 ← cnt / 8#usize
        let (i4, index_mut_back) ← B.index_mut_usize i3
        let i5 ← lift (i4 ||| i2)
        mix_in_active_fields_loop ⟨⟨s, i + 1⟩, c⟩ (index_mut_back i5)) ⦃ R => _ ⦄
      step as ⟨ i1, hi1 ⟩
      step as ⟨ i2, hi2bv, hi2 ⟩
      step as ⟨ i3, hi3 ⟩
      step with alloc.vec.Vec.index_mut_usize_spec B i3 (by rw [hi3, hcnt]; exact hiB)
        as ⟨ i4, back, hi4, hback ⟩
      simp only [lift, bind_ok]
      have hk : i % 8 < 8 := Nat.mod_lt _ (by norm_num)
      have hi2' : i2.val = 2 ^ (i % 8) := by rw [hi2bv, hi1, hcnt]; exact one_shl_u8 _ hk
      have hi3' : i3.val = i / 8 := by rw [hi3, hcnt]
      rw [hback]
      have hlen : (B.set i3 (i4 ||| i2)).length = B.length := by simp
      refine mix_in_active_fields_loop.spec s (i + 1) c hitc (by omega) _ (by rw [hlen, hB]) ?_
      intro j hj o ho
      have hjB : j < B.length := by rwa [hlen] at hj
      by_cases hjd : j = i / 8
      · subst hjd
        have hget : ((B.set i3 (i4 ||| i2)).val[i / 8]'hj) = i4 ||| i2 := by
          simp [alloc.vec.Vec.set_val_eq, hi3']
        rw [hget, UScalar.val_or, Nat.testBit_lor, hi2', Nat.testBit_two_pow, hi4,
          show (B.val[i3.val]'(by rw [hi3']; exact hjB)) = B.val[i / 8]'hjB by simp [hi3'],
          hinv _ hjB o ho]
        by_cases ho' : o = i % 8
        · subst ho'
          have hp : i / 8 * 8 + i % 8 = i := by omega
          have : s.val[i / 8 * 8 + i % 8]? = some true := by
            rw [hp, List.getElem?_eq_getElem h, hb]
          simp [this]
          omega
        · have : decide (i % 8 = o) = false := by simp; omega
          rw [this, Bool.or_false]
          congr 1
          simp only [decide_eq_decide]
          omega
      · have hget : ((B.set i3 (i4 ||| i2)).val[j]'hj) = B.val[j]'hjB := by
          simp [alloc.vec.Vec.set_val_eq, List.getElem_set_ne (show i3.val ≠ j by omega)]
        rw [hget, hinv j hjB o ho]
        congr 1
        simp only [decide_eq_decide]
        omega
    · have hb' : s.val[i]'h = false := by simpa using hb
      simp only [hb']
      refine mix_in_active_fields_loop.spec s (i + 1) c hitc (by omega) B hB ?_
      intro j hj o ho
      rw [hinv j hj o ho]
      by_cases hp : j * 8 + o = i
      · have : s.val[j * 8 + o]? = some false := by rw [hp, List.getElem?_eq_getElem h, hb']
        simp [this]
      · congr 1
        simp only [decide_eq_decide]
        omega
  · step with enumerate_slice_next_none s i cnt (by omega) as ⟨ o, it, ho ⟩
    subst ho
    simp only [WP.spec_ok]
    refine ⟨hB, fun j hj o ho => ?_⟩
    rw [hinv j hj o ho]
    by_cases hp : j * 8 + o < i
    · simp [hp]
    · have : s.val[j * 8 + o]? = none := List.getElem?_eq_none (by simp only [Slice.length] at h; omega)
      simp [hp, this]
termination_by s.length - i
decreasing_by all_goals omega

section Hashed

variable {H : Type} (inst : Sha256Hasher H) (h : H) (hl : Lawful inst h)

include hl in
/-- **`mix_in_active_fields` is the specification's `mixIn` with `activeFieldsWord`**, for
every legal EIP-7495 configuration: at most 256 positions, the last one active. -/
theorem mix_in_active_fields.spec (root : Node) (active : Slice Bool)
    (hlen : active.length ≤ 256) (hlast : active.val.getLast? = some true) :
    mix_in_active_fields inst h root active ⦃ r =>
      bytes r.val = mixIn (bytes root.val) (activeFieldsWord active.val) ⦄ := by
  unfold mix_in_active_fields
  have hle : Slice.len active ≤ 256#usize := by simpa [Slice.length] using hlen
  simp only [hle, ↓reduceIte, core.slice.Slice.last, hlast, bind_ok, massert, ↓reduceIte]
  have hn : 0 < active.length := by
    rcases hv : active.val with _ | ⟨ a, l ⟩
    · rw [hv] at hlast; simp at hlast
    · simp [Slice.length, hv]
  step with core.num.Usize.div_ceil.spec active.len 8#usize (by decide) as ⟨ L, hL ⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 L rfl as ⟨ B0, hB0, hB0l ⟩
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  have hn8 : active.len.val = active.length := by simp [Slice.length]
  have hL' : L.val = (active.length + 7) / 8 := by
    rw [hL, Nat.ceilDiv_eq_add_pred_div, hn8, show active.length + 8 - 1 = active.length + 7 by omega]
  step with mix_in_active_fields_loop.spec active 0 0#usize rfl (by omega) B0
    (by rw [hB0l, hL']) (by
      intro j hj o ho
      simp [hB0]) as ⟨ R, hRl, hR ⟩
  step with pack_bits.spec R.deref active.len as ⟨ v, hv ⟩
  have hRsz : (bytes R.val).size = (active.length + 7) / 8 := by
    simp only [Libssz.Proofs.bytes_size]; exact hRl
  have htake : R.deref.val.take ((active.len.val + 7) / 8) = R.val := by
    have hRv : R.val.length = (active.length + 7) / 8 := hRl
    have hd : R.deref.val = R.val := by simp [alloc.vec.Vec.deref]
    rw [hn8, hd]
    exact List.take_of_length_le (by omega)
  rw [htake, packBytes_one _ (by omega) (by omega)] at hv
  have hv1 : v.val.length = 1 := by
    have := congrArg Array.size hv; simpa using this
  obtain ⟨ c0, hc0 ⟩ : ∃ c0, v.val = [c0] := by
    rcases hvv : v.val with _ | ⟨ a, _ | ⟨ b, l ⟩ ⟩ <;> rw [hvv] at hv1 <;> simp at hv1
    exact ⟨ a, rfl ⟩
  have hc0b : bytes c0.val = bytes R.val ++ Array.replicate (32 - (bytes R.val).size) 0 := by
    have := congrArg (fun a => a[0]?) hv
    simpa [chunksOf, hc0] using this
  simp only [core.slice.Slice.first, alloc.vec.Vec.deref, Slice.from_val, hc0, List.head?_cons,
    bind_ok,
    core.option.OptionShared0T.copied, core.option.Option.unwrap_or, lift]
  have hw : bytes R.val ++ Array.replicate (32 - (bytes R.val).size) 0 =
      activeFieldsWord active.val := by
    have hL32 : (bytes R.val).size ≤ 32 := by omega
    have hpk : activeFieldsWord active.val = packBits active.val.toArray 32 := rfl
    rw [hpk]
    apply Array.ext
    · simp only [Array.size_append, Array.size_replicate, packBits, Array.size_ofFn]
      omega
    · intro j h1 h2
      have hj : j < 32 := by simpa [packBits] using h2
      apply byte_eq_of_testBit
      intro o ho
      rw [packBits_testBit _ 32 j o hj ho, List.getElem?_toArray]
      by_cases hjR : j < (bytes R.val).size
      · rw [Array.getElem_append_left hjR, Libssz.SszTypes.bytes_getElem,
          Libssz.Proofs.byte_toNat, hR j (by simpa using hjR) o ho, Nat.mul_comm]
      · rw [Array.getElem_append_right (by omega), Array.getElem_replicate]
        have : active.val[j * 8 + o]? = none :=
          List.getElem?_eq_none (by simp only [Slice.length] at hRsz; omega)
        simp [this]
  step with hash_nodes.spec inst h hl root c0 as ⟨ r, hr ⟩
  rw [hr, mixIn_eq, hc0b, hw]

/-- **More than 256 positions panic**: they would fall outside the one node that is mixed in. -/
theorem mix_in_active_fields.panics_of_long (root : Node) (active : Slice Bool)
    (hlen : 256 < active.length) :
    mix_in_active_fields inst h root active = fail .panic := by
  unfold mix_in_active_fields
  have hgt : ¬ Slice.len active ≤ 256#usize := by
    simp only [Slice.length] at hlen; scalar_tac
  have h1 : core.fmt.rt.Argument.new_display Usize.Insts.CoreFmtDisplay active.len =
      ok (show core.fmt.rt.Argument from ()) := rfl
  have h2 : ∀ {N M : Std.Usize} (a : Std.Array Std.U8 N) (b : Std.Array core.fmt.rt.Argument M),
      core.fmt.Arguments.new a b = ok (show core.fmt.Arguments from ()) := fun _ _ => rfl
  simp only [hgt, ↓reduceIte]
  rw [h1]
  erw [bind_ok]
  rw [h2]
  erw [bind_ok]

/-- **A configuration that is empty or ends in an inactive position fails its assertion**
(a panic in Rust): trailing inactive positions would not show in the node. -/
theorem mix_in_active_fields.fails_of_last (root : Node) (active : Slice Bool)
    (hlen : active.length ≤ 256) (hlast : active.val.getLast? ≠ some true) :
    mix_in_active_fields inst h root active = fail .assertionFailure := by
  unfold mix_in_active_fields
  have hle : Slice.len active ≤ 256#usize := by simpa [Slice.length] using hlen
  have hb : (match active.val.getLast? with | none => false | some b => b) = false := by
    rcases hv : active.val.getLast? with _ | b
    · rfl
    · rw [hv] at hlast; cases b <;> simp_all
  simp only [hle, ↓reduceIte, core.slice.Slice.last, bind_ok]
  split <;> rename_i heq <;> simp_all [massert]

end Hashed

end Libssz.Merkle
