module
public import Libssz.Proofs.Defaults
public import Libssz.Proofs.FixedContainers
@[expose] public section

/-!
# The slice decode that `ssz-derive` writes, for any fixed-size container

For a fixed-size container, the `ssz_decode_fixed_vec` of `ssz-derive` rejects an input whose
length is not a multiple of the item size, then decodes each chunk of `size` bytes in a loop.
The loop does not call the item's `from_ssz_bytes`: it decodes the fields of the chunk inline,
without the length check. Every derived container gets its own copy of this code, so Aeneas
gives each one its own method and three loops: the in-place loop, the loop for a size of `0`
(which never runs: the size is positive) and the loop for a variable-size item (which never
runs either).

`derivedDecodeVecBody` is the method, with the item's `is_fixed_size`, `fixed_size` and the three
loops as parameters. Each copy is one by unfolding (`rfl`). The loop differs from one container
to the next, since it decodes the fields inline; `DecodeStep` says what one turn of it must do:
decode the chunk as EthLib does and go on, or stop with an error that matches EthLib's. Each
instance proves it for its own loop. `derived_decode_fixed_vec.spec` then gives, once, the decode
of the whole slice, and `decode_fixed_list.spec` the decode of a list of such items.

The tactics `loop_chunk`, `loop_field` and `loop_push` prove `DecodeStep` for a loop that
cuts the chunk, decodes each field with `split_at` (as `fixed_field` does for
`from_ssz_bytes`) and pushes the item.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Ssz
open libssz_codec
open Libssz.Proofs
open Libssz.StdModel (chunk)

namespace Libssz.Proofs

/-! ## The code of the derive, for any item -/

/-- The type of the loops of the derived `ssz_decode_fixed_vec`: the input, the item size, the
item count, the items decoded so far and the index of the next chunk. -/
abbrev DecodeLoop (T : Type) : Type :=
  Slice Std.U8 → Std.Usize → Std.Usize → alloc.vec.Vec T → Std.Usize →
    Result (core.result.Result (alloc.vec.Vec T) error.DecodeError)

/-- The derived `ssz_decode_fixed_vec`: for a fixed-size item of positive size, reject a length
that is not a multiple of the size, then run `loop0` on the chunks; `loop1` (size `0`) and
`loop2` (a variable-size item) are the other branches. -/
def derivedDecodeVecBody {T : Type} (isFixed : Result Bool) (fixedSize : Result Std.Usize)
    (loop0 loop1 loop2 : DecodeLoop T) (bytes : Slice Std.U8) :
    Result (core.result.Result (alloc.vec.Vec T) error.DecodeError) := do
  let b ← isFixed
  if b
  then
    let item_size ← fixedSize
    if item_size > 0#usize
    then
      let i := Slice.len bytes
      let i1 ← i % item_size
      if i1 != 0#usize
      then
        let i2 := Slice.len bytes
        ok (core.result.Result.Err (error.DecodeError.InvalidByteLength item_size i2))
      else
        let count ←
          if item_size > 0#usize
          then let i2 := Slice.len bytes
               i2 / item_size
          else ok 0#usize
        let result := alloc.vec.Vec.with_capacity T count
        massert (item_size != 0#usize)
        loop0 bytes item_size count result 0#usize
    else
      let count ←
        if item_size > 0#usize
        then let i := Slice.len bytes
             i / item_size
        else ok 0#usize
      let result := alloc.vec.Vec.with_capacity T count
      massert (item_size != 0#usize)
      loop1 bytes item_size count result 0#usize
  else
    let item_size ← fixedSize
    massert (item_size != 0#usize)
    let i := Slice.len bytes
    let count ← i / item_size
    let result := alloc.vec.Vec.with_capacity T count
    loop2 bytes item_size count result 0#usize

/-- **One turn of the in-place loop**, for chunks of `k` bytes: at chunk `i` of a slice that
holds it, either EthLib decodes the chunk to the value of some `v`, and the loop goes on with
`v` pushed and `i + 1`, or EthLib rejects it, and the loop stops with a matching error. -/
def DecodeStep {T : Type} (d : Desc) (toV : T → Value) (k : Std.Usize) (loop : DecodeLoop T) :
    Prop :=
  ∀ (s : Slice Std.U8) (count : Std.Usize) (result : alloc.vec.Vec T) (i : Std.Usize)
    (P : core.result.Result (alloc.vec.Vec T) error.DecodeError → Prop),
    i.val < count.val → (i.val + 1) * k.val ≤ s.length → result.length = i.val →
    (∀ v, deserialize d (bytes (chunk k.val s.val i.val)) = .ok (toV v) →
      ∀ (result1 : alloc.vec.Vec T) (i1 : Std.Usize), result1.val = result.val ++ [v] →
        i1.val = i.val + 1 → loop s k count result1 i1 ⦃ r => P r ⦄) →
    (∀ e e', deserialize d (bytes (chunk k.val s.val i.val)) = .error e' → ErrMatch e e' →
      P (.Err e)) →
    loop s k count result i ⦃ r => P r ⦄

/-! ## The proofs -/

/-- **The in-place loop**: from chunk `i` on, the items decode as EthLib decodes each chunk,
and the first chunk that EthLib rejects gives the error. -/
theorem derived_decode_loop.spec {T : Type} (d : Desc) (toV : T → Value) (k : Std.Usize)
    (loop : DecodeLoop T) (hstep : DecodeStep d toV k loop)
    (hstop : ∀ s count result i, count.val ≤ i.val → loop s k count result i = ok (.Ok result))
    (s : Slice Std.U8) (count : Std.Usize) (hc : count.val * k.val ≤ s.length)
    (result : alloc.vec.Vec T) (i : Std.Usize) (hi : i.val ≤ count.val)
    (hrl : result.length = i.val) :
    loop s k count result i ⦃ r =>
      match r with
      | .Ok v => ∃ tail, v.val = result.val ++ tail ∧
          deserializeEach d
            ((List.range' i.val (count.val - i.val)).map (fun j => bytes (chunk k.val s.val j)))
            = .ok (tail.map toV)
      | .Err e => ∃ e', deserializeEach d
          ((List.range' i.val (count.val - i.val)).map (fun j => bytes (chunk k.val s.val j))) =
            .error e' ∧
          ErrMatch e e' ⦄ := by
  by_cases hlt : i.val < count.val
  · have hend : (i.val + 1) * k.val ≤ s.length :=
      le_trans (Nat.mul_le_mul_right _ hlt) hc
    have hsplit : List.range' i.val (count.val - i.val) =
        i.val :: List.range' (i.val + 1) (count.val - (i.val + 1)) := by
      rw [show count.val - i.val = (count.val - (i.val + 1)) + 1 by omega, List.range'_succ]
    apply hstep s count result i _ hlt hend hrl
    · intro v hv result1 i1 hres1 hi1
      apply WP.spec_mono
        (derived_decode_loop.spec d toV k loop hstep hstop s count hc result1 i1 (by omega)
          (by simp only [alloc.vec.Vec.length] at hrl ⊢; rw [hres1]; simp [hrl, hi1]))
      intro r hr
      rw [hsplit, List.map_cons, deserializeEach_cons, hv]
      rw [hi1] at hr
      rcases r with w | e
      · obtain ⟨ tail, hw, htail ⟩ := hr
        refine ⟨ v :: tail, by simp [hw, hres1], ?_ ⟩
        simp [htail]
      · obtain ⟨ e', he', hm ⟩ := hr
        refine ⟨ e', ?_, hm ⟩
        simp [he']
    · intro e e' he hm
      refine ⟨ e', ?_, hm ⟩
      rw [hsplit, List.map_cons, deserializeEach_cons, he]
      rfl
  · rw [hstop s count result i (by omega), WP.spec_ok]
    have : i.val = count.val := by omega
    refine ⟨ [], by simp, ?_ ⟩
    rw [this, Nat.sub_self, List.range'_zero, List.map_nil, deserializeEach_nil]
    rfl
termination_by count.val - i.val
decreasing_by omega

/-- **The derived `ssz_decode_fixed_vec`**, for a fixed-size item of `fixed_size` `k > 0` whose
loop turns satisfy `DecodeStep`, on a whole number of chunks: the result agrees with EthLib's
decode of each `k`-byte chunk, in order. -/
theorem derived_decode_fixed_vec.spec {T : Type} (d : Desc) (toV : T → Value) (k : Std.Usize)
    (hk0 : 0 < k.val) (isFixed : Result Bool) (fixedSize : Result Std.Usize)
    (hfix : isFixed = ok true) (hk : fixedSize = ok k) (loop0 loop1 loop2 : DecodeLoop T)
    (hstep : DecodeStep d toV k loop0)
    (hstop : ∀ s count result i, count.val ≤ i.val → loop0 s k count result i = ok (.Ok result))
    (decodeVec : Slice Std.U8 → Result (core.result.Result (alloc.vec.Vec T) error.DecodeError))
    (hvec : ∀ s, decodeVec s = derivedDecodeVecBody isFixed fixedSize loop0 loop1 loop2 s)
    (s : Slice Std.U8) (hm : s.length % k.val = 0) :
    decodeVec s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec T => .seq (v.val.map toV)) r
        (Value.seq <$> deserializeEach d
          ((List.range (s.length / k.val)).map (fun j => bytes (chunk k.val s.val j)))) ⦄ := by
  rw [hvec]
  unfold derivedDecodeVecBody
  have hpos : k > 0#usize := by scalar_tac
  have hne : (k != 0#usize) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h; rw [h] at hk0; simp at hk0
  simp only [hfix, hk, bind_ok, ↓reduceIte, hpos, massert, hne]
  have hlen := Slice.len_val s
  step as ⟨ i1, hi1 ⟩
  have hi1' : ¬ (i1 != 0#usize) = true := by
    simp only [bne_iff_ne, ne_eq, not_not]
    apply UScalar.eq_of_val_eq
    rw [hi1, hlen]; simpa using hm
  simp only [hi1', Bool.false_eq_true, ↓reduceIte]
  step as ⟨ count, hcount ⟩
  have hc : count.val * k.val ≤ s.length := by
    rw [hcount, hlen]; exact Nat.div_mul_le_self _ _
  apply WP.spec_mono
    (derived_decode_loop.spec d toV k loop0 hstep hstop s count hc
      (alloc.vec.Vec.with_capacity T count) 0#usize (by simp)
      (by simp [alloc.vec.Vec.with_capacity]))
  intro r hr
  have hrange : List.range' (0#usize).val (count.val - (0#usize).val) =
      List.range (s.length / k.val) := by
    simp [List.range_eq_range', hcount, hlen]
  rw [hrange] at hr
  rcases r with v | e
  · obtain ⟨ tail, hv, htail ⟩ := hr
    rw [htail]
    simp [Agrees, hv, alloc.vec.Vec.with_capacity]
  · obtain ⟨ e', he', hm ⟩ := hr
    rw [he']
    exact hm

/-! ## Tactics for the proofs of `DecodeStep` -/

/-- The start of a turn of the in-place loop, after `intro s count result i P hlt hend hrl hok
herr`: it cuts the chunk `rem` of `w` bytes (`hremv`, `hreml`) and rewrites EthLib's decode of
the chunk, in `hok` and `herr`, into the decode of its fields (`eth_decode_fixed` with the
widths `ws` and the field list `fields`). -/
syntax "loop_chunk " ident ", " term ", " term ", " term : tactic

set_option hygiene false in
macro_rules
  | `(tactic| loop_chunk $loop, $w, $ws, $fields) => `(tactic| (
      unfold $loop
      simp only [show i < count by scalar_tac, ↓reduceIte]
      step as ⟨ a, ha ⟩
      step as ⟨ i1, hi1 ⟩
      step as ⟨ b, hb ⟩
      step as ⟨ rem, hrem, _ ⟩
      have hremv : rem.val = Libssz.StdModel.chunk $w s.val i.val := by
        rw [hrem, List.slice, ha, hb, hi1, Libssz.StdModel.chunk]
        congr 1
        simp only [Nat.add_mul, Nat.one_mul]; omega
      have hreml : rem.val.length = $w := by
        rw [hremv, Libssz.StdModel.chunk, List.length_take, List.length_drop]
        have hw : (UScalar.ofNat (ty := .Usize) $w).val = $w := rfl
        simp only [Slice.length, hw] at hend
        rw [Nat.add_mul] at hend
        omega
      rw [show Libssz.StdModel.chunk (UScalar.ofNat (ty := .Usize) $w).val s.val i.val = rem.val from
        hremv.symm] at hok herr
      rw [eth_decode_fixed _ _ $ws rfl _ (by rw [bytes_size]; omega)] at hok herr
      simp only [bytes_size, hreml, cuts, $fields:term, List.sum_cons, List.sum_nil,
        Nat.reduceAdd, ne_eq, not_true_eq_false, ↓reduceIte] at hok herr
      repeat rw [deserializeFields] at hok herr))

/-- One field of a turn of the in-place loop, like `fixed_field`: it cuts `sl` from `cur` at
`w`, decodes it with `spec`, and either stops with `herr` (the field fails, and so does
EthLib's decode of the chunk), or puts the field's value into `hok` and `herr`. -/
syntax "loop_field " ident ident ident " := " term ", " term " from " term " using " term :
  tactic

set_option hygiene false in
macro_rules
  | `(tactic| loop_field $sl $rest $hrest := $cur, $w from $prev using $spec) => `(tactic| (
      step with core.slice.Slice.split_at.spec $cur $w
        (by rw [Slice.length, $prev:term, List.length_drop]; scalar_tac)
        as ⟨ $sl:ident, $rest:ident, hsll, _, hsl, $hrest:ident ⟩
      rw [$prev:term] at hsl
      rw [$prev:term, List.drop_drop] at $hrest:ident
      step with $spec $sl
        (by simp only [Slice.length, hsl, List.length_take, List.length_drop]; scalar_tac)
        as ⟨ x, hx ⟩
      simp only [hsl, bytes_take_drop, Nat.reduceAdd, Nat.add_zero] at hx
      try simp only [Nat.add_zero] at $hrest:ident
      rcases x with v | e
      swap
      · obtain ⟨e', he', hm⟩ := Agrees.err_eq hx
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
        exact herr e e' (by rw [he']; rfl) hm
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [Agrees.ok_eq hx] at hok herr
      simp only [ex_ok_bind] at hok herr))

/-- The end of a turn of the in-place loop: push the item and go on with `hok`. -/
syntax "loop_push" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| loop_push) => `(tactic| (
      step as ⟨ result1, hres1 ⟩
      refine hok _ ?_ result1 i1 hres1 (by scalar_tac)
      rfl))

end Libssz.Proofs
