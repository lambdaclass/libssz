module
public import Libssz.Proofs.FixedContainers
public import Libssz.Proofs.VarEncode
@[expose] public section

/-!
# The slice encode that `ssz-derive` writes, for any fixed-size container

For a container whose fields can all be written in place, the `ssz_append_fixed_slice` of
`ssz-derive` grows the buffer by batches of `per = 1024 / size` items (at least one) and
writes each item into its segment with `ssz_write_fixed`. Every derived container gets its own
copy of this code, so Aeneas gives each one its own four functions: the outer and inner loops of
the in-place path, the loop of the fallback path (one `ssz_append` per item), and the method.
The theorem leaves the fallback loop free: when the item is written in place, it never runs.

`derivedInnerBody`, `derivedOuterBody` and `derivedSliceBody` are that code, with the item's
`ssz_write_fixed`, `fixed_size` and `ssz_has_write_fixed` as parameters. Each copy is one of
them by unfolding (`rfl`). `derived_append_fixed_slice.spec` proves, once, that the method
appends the encodings of the items, from the theorem of the item's `ssz_write_fixed`.

The instances for the fixed-size containers of `verif_example.rs` of the codec are at the end.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Ssz
open libssz_codec
open Libssz.Proofs

namespace Libssz.Proofs

/-! ## The code of the derive, for any item -/

/-- The inner loop of the derived `ssz_append_fixed_slice`, one step: item `i + j` is written
with `write` into its segment `[start + j · size, start + (j + 1) · size)`, then `loop` goes on
with `j + 1`. -/
def derivedInnerBody {T : Type} (write : T → Slice Std.U8 → Result (Slice Std.U8))
    (loop : Slice T → alloc.vec.Vec Std.U8 → Std.Usize → Std.Usize → Std.Usize →
      Std.Usize → Std.Usize → Result (alloc.vec.Vec Std.U8))
    (items : Slice T) (buf : alloc.vec.Vec Std.U8) (size i m start j : Std.Usize) :
    Result (alloc.vec.Vec Std.U8) := do
  if j < m
  then
    let i0 ← j * size
    let at' ← start + i0
    let i1 ← i + j
    let c ← Slice.index_usize items i1
    let i2 ← at' + size
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) buf
        { start := at', «end» := i2 }
    let s1 ← write c s
    let j1 ← j + 1#usize
    let buf1 := index_mut_back s1
    loop items buf1 size i m start j1
  else ok buf

/-- The outer loop of the derived `ssz_append_fixed_slice`, one step: the next batch of
`m = min(per, len - i)` items grows the buffer by `size · m` bytes of `0xff`, `inner` writes
them, then `loop` goes on with `i + m`. -/
def derivedOuterBody {T : Type}
    (inner : Slice T → alloc.vec.Vec Std.U8 → Std.Usize → Std.Usize → Std.Usize →
      Std.Usize → Std.Usize → Result (alloc.vec.Vec Std.U8))
    (loop : Slice T → alloc.vec.Vec Std.U8 → Std.Usize → Std.Usize → Std.Usize →
      Result (alloc.vec.Vec Std.U8))
    (items : Slice T) (buf : alloc.vec.Vec Std.U8) (size per i : Std.Usize) :
    Result (alloc.vec.Vec Std.U8) := do
  let n := Slice.len items
  if i < n
  then
    let n1 := Slice.len items
    let i2 ← n1 - i
    let m ←
      if i2 < per
      then let i3 := Slice.len items
           i3 - i
      else ok per
    let start := alloc.vec.Vec.len buf
    let i3 ← size * m
    let i4 ← start + i3
    let buf1 ← alloc.vec.Vec.resize core.clone.CloneU8 buf i4 255#u8
    let buf2 ← inner items buf1 size i m start 0#usize
    let i1 ← i + m
    loop items buf2 size per i1
  else ok buf

/-- The derived `ssz_append_fixed_slice`: reserve `size · len` bytes, then, if the item is
written in place, the batches of `outer` with `per = 1024 / size` (one item per batch if
`size` is `0` or at least `1024`); otherwise `appendLoop`, one `ssz_append` per item. -/
def derivedSliceBody {T : Type} (fixedSize : Result Std.Usize) (hasWrite : Result Bool)
    (outer : Slice T → alloc.vec.Vec Std.U8 → Std.Usize → Std.Usize → Std.Usize →
      Result (alloc.vec.Vec Std.U8))
    (appendLoop : Slice T → alloc.vec.Vec Std.U8 → Std.Usize → Result (alloc.vec.Vec Std.U8))
    (items : Slice T) (buf : alloc.vec.Vec Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let size ← fixedSize
  let i := Slice.len items
  let i1 ← size * i
  let buf1 ← _root_.alloc.vec.Vec.reserve alloc.alloc.Global buf i1
  let b ← hasWrite
  if b
  then
    let per ←
      if size = 0#usize
      then ok 1#usize
      else if size >= 1024#usize
           then ok 1#usize
           else 1024#usize / size
    outer items buf1 size per 0#usize
  else appendLoop items buf1 0#usize

/-! ## The proofs -/

section Generic

variable {T : Type} (write : T → Slice Std.U8 → Result (Slice Std.U8)) (encOf : T → Bytes)
  (w : Std.Usize) (hw : ∀ x, (encOf x).size = w.val)
  (hwrite : ∀ (x : T) (out : Slice Std.U8), out.length = w.val →
    write x out ⦃ out' => bytes out'.val = encOf x ⦄)

include hw in
private theorem concat_size (l : List T) :
    (concatParts (l.map encOf)).size = w.val * l.length := by
  rw [concatParts_size w.val _ (by
    simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact hw x)]
  simp [Nat.mul_comm]

include hw hwrite in
/-- The inner loop: writes items `i + j, …, i + m - 1` into their segments of the zone that the
outer loop grew. -/
theorem derived_inner.spec
    (inner : Slice T → alloc.vec.Vec Std.U8 → Std.Usize → Std.Usize → Std.Usize →
      Std.Usize → Std.Usize → Result (alloc.vec.Vec Std.U8))
    (hinner : ∀ items buf size i m start j,
      inner items buf size i m start j = derivedInnerBody write inner items buf size i m start j)
    (items : Slice T) (buf : alloc.vec.Vec Std.U8) (i m start j : Std.Usize)
    (L W R : List Std.U8)
    (hbuf : buf.val = L ++ W ++ R) (hL : L.length = start.val)
    (hW : bytes W = concatParts (((items.val.drop i.val).take j.val).map encOf))
    (hR : R.length = w.val * (m.val - j.val)) (hj : j.val ≤ m.val)
    (him : i.val + m.val ≤ items.length) (hmax : start.val + w.val * m.val ≤ Usize.max) :
    inner items buf w i m start j ⦃ buf' =>
      bytes buf'.val =
        bytes L ++ concatParts (((items.val.drop i.val).take m.val).map encOf) ⦄ := by
  rw [hinner]
  unfold derivedInnerBody
  have hWl : W.length = w.val * j.val := by
    have := congrArg Array.size hW
    rw [bytes_size, concat_size encOf w hw] at this
    rw [this]; simp only [Slice.length] at him; simp; omega
  have hbl : buf.length = start.val + w.val * m.val := by
    simp only [alloc.vec.Vec.length, hbuf, List.length_append, hL, hWl, hR]
    have : w.val * j.val + w.val * (m.val - j.val) = w.val * m.val := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  spec_split
  · have hjlt : j.val < m.val := by scalar_tac
    have hk1 : j.val * w.val + w.val ≤ w.val * m.val := by
      have := Nat.mul_le_mul_left w.val (Nat.succ_le_of_lt hjlt)
      rw [Nat.mul_succ] at this; rw [Nat.mul_comm j.val]; exact this
    have hcomm : j.val * w.val = w.val * j.val := Nat.mul_comm _ _
    have hsub : w.val * (m.val - j.val) = w.val * (m.val - (j.val + 1)) + w.val := by
      rw [← Nat.mul_succ]; congr 1; omega
    step as ⟨ i0, hi0 ⟩
    step as ⟨ at', hat ⟩
    step as ⟨ i1, hi1 ⟩
    step as ⟨ x, hx ⟩
    step as ⟨ i2, hi2 ⟩
    step with alloc.vec.Vec.index_mut_Range_spec buf { start := at', «end» := i2 }
      (by scalar_tac) (by scalar_tac) as ⟨ s, back, hs, hsl, hback ⟩
    step with hwrite x s (by scalar_tac) as ⟨ s1, hs1 ⟩
    step as ⟨ j1, hj1 ⟩
    have hs1l : s1.val.length = w.val := by
      have := slice_len_of_bytes hs1; simpa [hw] using this
    apply derived_inner.spec inner hinner items _ i m start j1 L (W ++ s1.val)
      (R.drop w.val) ?_ hL ?_ ?_ (by scalar_tac) him hmax
    · rw [hback, vec_setSlice_val, hbuf, show at'.val = (L ++ W).length by
        simp only [List.length_append, hL, hWl]; omega, setSlice!_append _ _ _ (by
        rw [hs1l, hR]; omega), hs1l]
      simp only [List.append_assoc]
    · have hlt : j.val < (items.val.drop i.val).length := by
        simp only [List.length_drop]; simp only [Slice.length] at him; scalar_tac
      rw [bytes_append, hW, hs1, hj1, List.take_succ_eq_append_getElem hlt, List.map_append,
        concatParts_append]
      simp only [List.getElem_drop, List.map_cons, List.map_nil, concatParts, Array.append_empty]
      rw [hx]
      congr 3
    · simp only [List.length_drop, hR]; rw [hj1]; omega
  · have hjm : j.val = m.val := by scalar_tac
    have hR0 : R = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [hR, hjm]; simp
    rw [WP.spec_ok, hbuf, hR0, List.append_nil, bytes_append, hW, hjm]
termination_by m.val - j.val
decreasing_by scalar_decr_tac

include hw hwrite in
/-- The outer loop: grows the buffer by the next batch of at most `per` items and writes them
in place, until the end of the slice. -/
theorem derived_outer.spec
    (inner : Slice T → alloc.vec.Vec Std.U8 → Std.Usize → Std.Usize → Std.Usize →
      Std.Usize → Std.Usize → Result (alloc.vec.Vec Std.U8))
    (hinner : ∀ items buf size i m start j,
      inner items buf size i m start j = derivedInnerBody write inner items buf size i m start j)
    (outer : Slice T → alloc.vec.Vec Std.U8 → Std.Usize → Std.Usize → Std.Usize →
      Result (alloc.vec.Vec Std.U8))
    (houter : ∀ items buf size per i,
      outer items buf size per i = derivedOuterBody inner outer items buf size per i)
    (items : Slice T) (buf : alloc.vec.Vec Std.U8) (per i : Std.Usize) (hper : 0 < per.val)
    (hi : i.val ≤ items.length) (hb : buf.length + w.val * (items.length - i.val) ≤ Usize.max) :
    outer items buf w per i ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts ((items.val.drop i.val).map encOf) ⦄ := by
  rw [houter]
  unfold derivedOuterBody
  simp only [step_simps]
  spec_split
  · step as ⟨ i2, hi2 ⟩
    have hm : (if i2 < per then Slice.len items - i else ok per) =
        ok (if i2 < per then i2 else per) := by
      split
      · rw [show Slice.len items - i = ok i2 from ok_of_spec (by step; scalar_tac)]
      · rfl
    simp only [hm, bind_ok]
    generalize hmdef : (if i2 < per then i2 else per) = m
    have hm1 : 0 < m.val ∧ m.val ≤ items.length - i.val := by
      rw [← hmdef]; split <;> scalar_tac
    have hbl : buf.len.val = buf.length := by simp
    have hwm : w.val * m.val ≤ w.val * (items.length - i.val) := Nat.mul_le_mul_left _ hm1.2
    step as ⟨ i3, hi3 ⟩
    step as ⟨ i4, hi4 ⟩
    step with alloc.vec.Vec.resize_spec as ⟨ b1, hb1 ⟩
    have hb1v : b1.val = buf.val ++ [] ++ List.replicate (w.val * m.val) 255#u8 := by
      rw [hb1, resize_grow _ _ _ (by simp only [alloc.vec.Vec.length] at *; scalar_tac)]
      simp only [List.append_nil]
      congr 2; simp only [alloc.vec.Vec.length] at *; scalar_tac
    step with derived_inner.spec write encOf w hw hwrite inner hinner items b1 i m buf.len
      0#usize buf.val [] _ hb1v hbl.symm (by simp [bytes, concatParts]) (by simp) (by simp)
      (by scalar_tac) (by scalar_tac)
      as ⟨ b2, hb2 ⟩
    step as ⟨ i5, hi5 ⟩
    have hb2l : b2.length = buf.length + w.val * m.val := by
      have := congrArg Array.size hb2
      rw [bytes_size, Array.size_append, bytes_size, concat_size encOf w hw] at this
      simp only [alloc.vec.Vec.length, this, List.length_take, List.length_drop]
      simp only [Slice.length] at hm1
      rw [Nat.min_eq_left hm1.2]
    have hrest : w.val * (items.length - i.val) =
        w.val * m.val + w.val * (items.length - i5.val) := by
      rw [← Nat.mul_add]; congr 1; scalar_tac
    apply WP.spec_mono (derived_outer.spec inner hinner outer houter items b2 per i5 hper
      (by scalar_tac) (by rw [hb2l]; omega))
    intro b' h
    rw [h, hb2, Array.append_assoc, ← concatParts_append, ← List.map_append, hi5,
      ← List.drop_drop, List.take_append_drop]
  · have hil : i.val = items.length := by scalar_tac
    rw [WP.spec_ok, hil, List.drop_eq_nil_of_le (by simp [Slice.length])]
    simp [concatParts]
termination_by items.length - i.val
decreasing_by scalar_decr_tac

include hw hwrite in
/-- **The derived `ssz_append_fixed_slice`**: for a container of `fixed_size` `w` that is
written in place, it appends the encodings of the items, one after the other, if the item's
`ssz_write_fixed` writes its encoding into a segment of `w` bytes. The three equations say
that the functions Aeneas gives the container are the code of the derive. -/
theorem derived_append_fixed_slice.spec (fixedSize : Result Std.Usize)
    (hasWrite : Result Bool) (hfs : fixedSize = ok w) (hhw : hasWrite = ok true)
    (inner : Slice T → alloc.vec.Vec Std.U8 → Std.Usize → Std.Usize → Std.Usize →
      Std.Usize → Std.Usize → Result (alloc.vec.Vec Std.U8))
    (hinner : ∀ items buf size i m start j,
      inner items buf size i m start j = derivedInnerBody write inner items buf size i m start j)
    (outer : Slice T → alloc.vec.Vec Std.U8 → Std.Usize → Std.Usize → Std.Usize →
      Result (alloc.vec.Vec Std.U8))
    (houter : ∀ items buf size per i,
      outer items buf size per i = derivedOuterBody inner outer items buf size per i)
    (appendLoop : Slice T → alloc.vec.Vec Std.U8 → Std.Usize → Result (alloc.vec.Vec Std.U8))
    (slice : Slice T → alloc.vec.Vec Std.U8 → Result (alloc.vec.Vec Std.U8))
    (hslice : ∀ items buf,
      slice items buf = derivedSliceBody fixedSize hasWrite outer appendLoop items buf)
    (items : Slice T) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + w.val * items.length ≤ Usize.max) :
    slice items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map encOf) ⦄ := by
  rw [hslice]
  unfold derivedSliceBody
  simp only [hfs, hhw, _root_.alloc.vec.Vec.reserve, bind_ok, ↓reduceIte]
  have hwl : w.val * items.length ≤ Usize.max := by omega
  step as ⟨ n, hn ⟩
  have hout : ∀ per : Std.Usize, 0 < per.val →
      outer items buf w per 0#usize ⦃ buf' =>
        bytes buf'.val = bytes buf.val ++ concatParts (items.val.map encOf) ⦄ := fun per hp =>
    WP.spec_mono (derived_outer.spec write encOf w hw hwrite inner hinner outer houter items buf
      per 0#usize hp (by simp) (by simpa using h)) (fun b' hb' => by simpa using hb')
  split
  · rw [bind_ok]; exact hout 1#usize (by decide)
  · split
    · rw [bind_ok]; exact hout 1#usize (by decide)
    · have hw0 : 0 < w.val := by scalar_tac
      step as ⟨ per, hper ⟩
      exact hout per (by rw [hper]; exact Nat.div_pos (by scalar_tac) hw0)

end Generic

/-! ## The fixed-size containers of the codec -/

open verif_example.Checkpoint.Insts.LibsszEncodeSszEncode in
/-- **`Checkpoint::ssz_append_fixed_slice`**: the 40-byte encodings of the items, one after
the other. -/
theorem Checkpoint.ssz_append_fixed_slice.spec
    (items : Slice verif_example.Checkpoint)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 40 * items.length ≤ Usize.max) :
    verif_example.Checkpoint.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice
      items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map cpEnc) ⦄ :=
  derived_append_fixed_slice.spec _ cpEnc 40#usize cpEnc_size
    (fun x out ho => Checkpoint.ssz_write_fixed.bytes_spec x out ho) _ _
    Checkpoint.enc_fixed_size
    Checkpoint.has_write_fixed ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

open verif_example.Fork.Insts.LibsszEncodeSszEncode in
/-- **`Fork::ssz_append_fixed_slice`**: the 16-byte encodings of the items, one after
the other. -/
theorem Fork.ssz_append_fixed_slice.spec
    (items : Slice verif_example.Fork)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 16 * items.length ≤ Usize.max) :
    verif_example.Fork.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice
      items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map forkEnc) ⦄ :=
  derived_append_fixed_slice.spec _ forkEnc 16#usize forkEnc_size
    (fun x out ho => Fork.ssz_write_fixed.bytes_spec x out ho) _ _
    Fork.enc_fixed_size
    Fork.has_write_fixed ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

open verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode in
/-- **`BeaconBlockHeader::ssz_append_fixed_slice`**: the 112-byte encodings of the items, one after
the other. -/
theorem BeaconBlockHeader.ssz_append_fixed_slice.spec
    (items : Slice verif_example.BeaconBlockHeader)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 112 * items.length ≤ Usize.max) :
    verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice
      items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map bbhEnc) ⦄ :=
  derived_append_fixed_slice.spec _ bbhEnc 112#usize bbhEnc_size
    (fun x out ho => BeaconBlockHeader.ssz_write_fixed.bytes_spec x out ho) _ _
    BeaconBlockHeader.enc_fixed_size
    BeaconBlockHeader.has_write_fixed ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

open verif_example.Validator.Insts.LibsszEncodeSszEncode in
/-- **`Validator::ssz_append_fixed_slice`**: the 121-byte encodings of the items, one after
the other. -/
theorem Validator.ssz_append_fixed_slice.spec
    (items : Slice verif_example.Validator)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 121 * items.length ≤ Usize.max) :
    verif_example.Validator.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice
      items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map valEnc) ⦄ :=
  derived_append_fixed_slice.spec _ valEnc 121#usize valEnc_size
    (fun x out ho => Validator.ssz_write_fixed.bytes_spec x out ho) _ _
    Validator.enc_fixed_size
    Validator.has_write_fixed ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

open verif_example.AttestationData.Insts.LibsszEncodeSszEncode in
/-- **`AttestationData::ssz_append_fixed_slice`**: the 128-byte encodings of the items, one after
the other. -/
theorem AttestationData.ssz_append_fixed_slice.spec
    (items : Slice verif_example.AttestationData)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 128 * items.length ≤ Usize.max) :
    verif_example.AttestationData.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice
      items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map adEnc) ⦄ :=
  derived_append_fixed_slice.spec _ adEnc 128#usize adEnc_size
    (fun x out ho => AttestationData.ssz_write_fixed.bytes_spec x out ho) _ _
    AttestationData.enc_fixed_size
    AttestationData.has_write_fixed ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

end Libssz.Proofs
