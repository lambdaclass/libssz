module
public import Libssz.Proofs.Lists
public import Libssz.Proofs.Uint
@[expose] public section

/-!
# Trait defaults and `finish_fixed`, libssz ≡ EthLib

The default bodies of four `SszEncode` and `SszDecode` methods, for any item type whose own
methods meet their specification:

* the default `ssz_append_fixed_slice` appends the items one by one, and the default
  `ssz_fixed_slice_to_vec` writes them to an empty buffer. `bool`, `u8` and the derived
  containers keep the second default; `Bool.ssz_fixed_slice_to_vec.spec` and
  `U8.ssz_fixed_slice_to_vec.spec` apply it;
* the default `ssz_write_fixed` overwrites `out` with the encoding of the value;
* the default `ssz_decode_fixed_vec` decodes the whole chunks of `fixed_size` bytes, each as
  EthLib decodes it. The bytes after the last whole chunk are not read: the callers
  (`decode_list_with_max`, `decode_vector`) reject a length that is not a multiple of the item
  size first. `decode_fixed_list_default.spec` gives the whole list decode for any item that
  keeps the default.

`Vec::reserve` is modelled as the identity: in Rust it panics past `isize::MAX` bytes of
capacity, so the encode theorems say nothing about that case.

No extracted instance on this branch uses the defaults of `ssz_append_fixed_slice` and
`ssz_decode_fixed_vec`: the types of `verif_example` and `ssz-types` override them. The
`ethereum_types` impls and `#[ssz(transparent)]` newtypes keep them; the plain `impl_def` of
the pinned Aeneas cannot resolve such an instance, because it cannot unfold the loops of these
defaults.

`ContainerDecoder::finish_fixed` accepts exactly when the cursor is at the end of the input.
It is not linked to EthLib.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Ssz
open libssz_codec
open Libssz.Proofs
open Libssz.StdModel (chunk)

namespace Libssz.Proofs

/-! ## `ContainerDecoder::finish_fixed` -/

/-- **`ContainerDecoder::finish_fixed`**: `Ok` exactly when the cursor is at the end of the
input; otherwise the error carries the cursor and the length. -/
theorem ContainerDecoder.finish_fixed.spec (d : decode.ContainerDecoder) :
    decode.ContainerDecoder.finish_fixed d ⦃ r =>
      r = if d.cursor.val = d.bytes.length then .Ok ()
        else .Err (.AdditionalBytes d.cursor d.bytes.len) ⦄ := by
  unfold decode.ContainerDecoder.finish_fixed
  have hlen := Slice.len_val d.bytes
  by_cases h : d.cursor.val = d.bytes.length
  · have he : d.cursor = d.bytes.len := UScalar.eq_of_val_eq (by rw [hlen, h])
    simp [he]
  · have he : d.cursor ≠ d.bytes.len := fun he => h (by rw [he, hlen])
    simp [he, h]

/-! ## The default slice encode -/

/-- The loop of the default `ssz_append_fixed_slice`: from item `i` on, each item appends its
`w`-byte encoding. -/
theorem ssz_append_fixed_slice.default_loop.spec {T : Type} (inst : encode.SszEncode T)
    (encOf : T → Bytes) (w : Nat) (hw : ∀ x, (encOf x).size = w)
    (happ : ∀ (x : T) (b : alloc.vec.Vec Std.U8), b.length + w ≤ Usize.max →
      inst.ssz_append x b ⦃ b' => bytes b'.val = bytes b.val ++ encOf x ⦄)
    (items : Slice T) (buf : alloc.vec.Vec Std.U8) (i : Std.Usize)
    (hi : i.val ≤ items.length) (hb : buf.length + w * (items.length - i.val) ≤ Usize.max) :
    encode.SszEncode.ssz_append_fixed_slice.default_loop inst items buf i ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts ((items.val.drop i.val).map encOf) ⦄ := by
  unfold encode.SszEncode.ssz_append_fixed_slice.default_loop
  simp only [step_simps]
  spec_split
  · have hlt : i.val < items.length := by scalar_tac
    have hw1 : w ≤ w * (items.length - i.val) :=
      Nat.le_mul_of_pos_right w (by omega)
    step as ⟨ x, hx ⟩
    step with happ x buf (by omega) as ⟨ buf1, hbuf1 ⟩
    step as ⟨ i2, hi2 ⟩
    have hl1 : buf1.length = buf.length + w := by
      have := congrArg Array.size hbuf1
      simp only [bytes_size, Array.size_append, hw] at this
      simpa using this
    have hb2 : buf1.length + w * (items.length - i2.val) ≤ Usize.max := by
      rw [hl1, hi2, show items.length - (i.val + 1) = (items.length - i.val) - 1 by omega,
        Nat.mul_sub_one]
      omega
    apply WP.spec_mono
      (ssz_append_fixed_slice.default_loop.spec inst encOf w hw happ items buf1 i2
        (by scalar_tac) hb2)
    intro buf' h
    rw [h, hbuf1, hi2, Array.append_assoc]
    congr 1
    rw [List.drop_eq_getElem_cons hlt, List.map_cons, concatParts, ← hx]
  · simp only [WP.spec_ok]
    have : i.val = items.length := by scalar_tac
    rw [this, List.drop_eq_nil_of_le (by simp)]
    simp [concatParts]
termination_by items.length - i.val
decreasing_by scalar_decr_tac

/-- **The default `ssz_append_fixed_slice`**: it appends the encodings of the items, in order,
for any `T` of `fixed_size` `k` whose `ssz_append` appends a `k`-byte encoding. -/
theorem ssz_append_fixed_slice.default.spec {T : Type} (inst : encode.SszEncode T)
    (encOf : T → Bytes) (k : Std.Usize) (hk : inst.fixed_size = ok k)
    (hw : ∀ x, (encOf x).size = k.val)
    (happ : ∀ (x : T) (b : alloc.vec.Vec Std.U8), b.length + k.val ≤ Usize.max →
      inst.ssz_append x b ⦃ b' => bytes b'.val = bytes b.val ++ encOf x ⦄)
    (items : Slice T) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + k.val * items.length ≤ Usize.max) :
    encode.SszEncode.ssz_append_fixed_slice.default inst items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map encOf) ⦄ := by
  unfold encode.SszEncode.ssz_append_fixed_slice.default
  simp only [hk, bind_ok, alloc.vec.Vec.reserve]
  step as ⟨ n, hn ⟩
  apply WP.spec_mono
    (ssz_append_fixed_slice.default_loop.spec inst encOf k.val hw happ items buf 0#usize
      (by simp) (by simpa using hb))
  intro buf' h
  simpa using h

/-- **The default `ssz_fixed_slice_to_vec`**: the encodings of the items, if
`ssz_append_fixed_slice` appends them. -/
theorem ssz_fixed_slice_to_vec.default.spec {T : Type} (inst : encode.SszEncode T)
    (encOf : T → Bytes) (k : Std.Usize) (hk : inst.fixed_size = ok k)
    (hslice : ∀ (s : Slice T) (b : alloc.vec.Vec Std.U8),
      b.length + k.val * s.length ≤ Usize.max →
      inst.ssz_append_fixed_slice s b ⦃ b' =>
        bytes b'.val = bytes b.val ++ concatParts (s.val.map encOf) ⦄)
    (items : Slice T) (hsz : k.val * items.length ≤ Usize.max) :
    encode.SszEncode.ssz_fixed_slice_to_vec.default inst items ⦃ out =>
      bytes out.val = concatParts (items.val.map encOf) ⦄ := by
  unfold encode.SszEncode.ssz_fixed_slice_to_vec.default
  simp only [hk, bind_ok]
  step as ⟨ n, hn ⟩
  apply WP.spec_mono (hslice items (alloc.vec.Vec.with_capacity Std.U8 n)
    (by simpa [alloc.vec.Vec.with_capacity] using hsz))
  intro out h
  rw [h]
  simp [alloc.vec.Vec.with_capacity, bytes]

/-- **The default `ssz_write_fixed`**: `out` becomes the encoding of the value, if its length
is that of the encoding and `ssz_append` on an empty buffer writes the encoding. The
variable-size types keep this default (`Vec`, `SszList`, the bitlists, `ProgressiveList`), and
so do the integers `U64`…`U512` of `ethereum_types`. All of them also keep
`ssz_has_write_fixed = false`, so the direct-write path of a container never reaches it. -/
theorem ssz_write_fixed.default.spec {T : Type} (inst : encode.SszEncode T)
    (enc : Bytes) (x : T) (out : Slice Std.U8)
    (happ : ∀ b : alloc.vec.Vec Std.U8, b.val = [] →
      inst.ssz_append x b ⦃ b' => bytes b'.val = enc ⦄)
    (hout : out.length = enc.size) :
    encode.SszEncode.ssz_write_fixed.default inst x out ⦃ out' => bytes out'.val = enc ⦄ := by
  unfold encode.SszEncode.ssz_write_fixed.default
  step with happ (alloc.vec.Vec.with_capacity Std.U8 out.len)
    (by simp [alloc.vec.Vec.with_capacity]) as ⟨ tmp, htmp ⟩
  have hl : out.length = (alloc.vec.Vec.deref tmp).length := by
    have := congrArg Array.size htmp
    simp only [bytes_size] at this
    simp [alloc.vec.Vec.deref, hout, ← this]
  step with core.slice.Slice.copy_from_slice.step_spec _ out (alloc.vec.Vec.deref tmp) hl
    as ⟨ out', hout' ⟩
  rw [hout']
  simpa [alloc.vec.Vec.deref] using htmp

/-! ## The default slice decode -/

/-- The loop of the default `ssz_decode_fixed_vec`: from chunk `i` on, the items decode as
EthLib decodes each chunk, and the first chunk that EthLib rejects gives the error. -/
theorem ssz_decode_fixed_vec.default_loop.spec {T : Type} (inst : decode.SszDecode T)
    (d : Desc) (toV : T → Value) (k : Std.Usize)
    (hdec : ∀ s : Slice Std.U8, s.length = k.val →
      inst.from_ssz_bytes s ⦃ r => Agrees toV r (deserialize d (bytes s.val)) ⦄)
    (s : Slice Std.U8) (count : Std.Usize) (hc : count.val * k.val ≤ s.length)
    (result : alloc.vec.Vec T) (i : Std.Usize) (hi : i.val ≤ count.val)
    (hrl : result.length = i.val) :
    decode.SszDecode.ssz_decode_fixed_vec.default_loop inst s k count result i ⦃ r =>
      match r with
      | .Ok v => ∃ tail, v.val = result.val ++ tail ∧
          deserializeEach d
            ((List.range' i.val (count.val - i.val)).map (fun j => bytes (chunk k.val s.val j)))
            = .ok (tail.map toV)
      | .Err e => ∃ e', deserializeEach d
          ((List.range' i.val (count.val - i.val)).map (fun j => bytes (chunk k.val s.val j))) =
            .error e' ∧
          ErrMatch e e' ⦄ := by
  unfold decode.SszDecode.ssz_decode_fixed_vec.default_loop
  spec_split
  · have hlt : i.val < count.val := by scalar_tac
    have hend : (i.val + 1) * k.val ≤ s.length :=
      le_trans (Nat.mul_le_mul_right _ hlt) hc
    have hend' : i.val * k.val + k.val ≤ s.length := by
      rw [Nat.add_mul, Nat.one_mul] at hend; exact hend
    step as ⟨ a, ha ⟩
    step as ⟨ b, hb ⟩
    step as ⟨ c, hcv, hcl ⟩
    have hcval : c.val = (s.val.drop (i.val * k.val)).take k.val := by
      rw [hcv, List.slice, ha, hb]
      congr 1
      omega
    have hclen : c.length = k.val := by
      simp only [Slice.length, hcval, List.length_take, List.length_drop]
      rw [Nat.add_mul] at hend
      simp only [Slice.length] at hend
      omega
    have hsplit : List.range' i.val (count.val - i.val) =
        i.val :: List.range' (i.val + 1) (count.val - (i.val + 1)) := by
      rw [show count.val - i.val = (count.val - (i.val + 1)) + 1 by omega, List.range'_succ]
    have hchunk : bytes (Libssz.StdModel.chunk k.val s.val i.val) = bytes c.val := by
      rw [Libssz.StdModel.chunk, hcval]
    step with hdec c hclen as ⟨ r0, hr0 ⟩
    rcases r0 with x | e
    · have hd : deserialize d (bytes c.val) = .ok (toV x) := by
        cases hdd : deserialize d (bytes c.val) <;> simp_all [Agrees]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step as ⟨ result1, hres1 ⟩
      step as ⟨ i2, hi2 ⟩
      apply WP.spec_mono
        (ssz_decode_fixed_vec.default_loop.spec inst d toV k hdec s count hc result1 i2
          (by scalar_tac) (by simp [hres1, hrl]; scalar_tac))
      intro r hr
      rw [hsplit, List.map_cons, deserializeEach_cons, hchunk, hd]
      rw [hi2] at hr
      rcases r with v | e
      · obtain ⟨ tail, hv, htail ⟩ := hr
        refine ⟨ x :: tail, by simp [hv, hres1], ?_ ⟩
        simp [htail]
        rfl
      · obtain ⟨ e', he', hm ⟩ := hr
        refine ⟨ e', ?_, hm ⟩
        simp [he']
        rfl
    · obtain ⟨ e', hd, hm ⟩ :
          ∃ e', deserialize d (bytes c.val) = .error e' ∧ ErrMatch e e' := by
        cases hdd : deserialize d (bytes c.val) <;> simp_all [Agrees]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      simp only [bind_tc_ok, WP.spec_ok]
      refine ⟨ e', ?_, hm ⟩
      rw [hsplit, List.map_cons, deserializeEach_cons, hchunk, hd]
      rfl
  · simp only [WP.spec_ok]
    have : i.val = count.val := by scalar_tac
    refine ⟨ [], by simp, ?_ ⟩
    rw [this, Nat.sub_self, List.range'_zero, List.map_nil, deserializeEach_nil]
    rfl
termination_by count.val - i.val
decreasing_by scalar_decr_tac

/-- **The default `ssz_decode_fixed_vec`**, for any `T` of `fixed_size` `k > 0` whose
`from_ssz_bytes` agrees with EthLib on `k`-byte inputs: the result agrees with EthLib's decode
of each whole `k`-byte chunk, in order. The bytes after the last whole chunk are not read. -/
theorem ssz_decode_fixed_vec.default.spec {T : Type} (inst : decode.SszDecode T)
    (d : Desc) (toV : T → Value) (k : Std.Usize) (hk : inst.fixed_size = ok k) (hk0 : 0 < k.val)
    (hdec : ∀ s : Slice Std.U8, s.length = k.val →
      inst.from_ssz_bytes s ⦃ r => Agrees toV r (deserialize d (bytes s.val)) ⦄)
    (s : Slice Std.U8) :
    decode.SszDecode.ssz_decode_fixed_vec.default inst s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec T => .seq (v.val.map toV)) r
        (Value.seq <$> deserializeEach d
          ((List.range (s.length / k.val)).map (fun j => bytes (chunk k.val s.val j)))) ⦄ := by
  unfold decode.SszDecode.ssz_decode_fixed_vec.default
  have hne : (k != 0#usize) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h; rw [h] at hk0; simp at hk0
  simp only [hk, bind_ok, massert, hne, ↓reduceIte]
  have hlen := Slice.len_val s
  step as ⟨ count, hcount ⟩
  have hc : count.val * k.val ≤ s.length := by
    rw [hcount, hlen]; exact Nat.div_mul_le_self _ _
  apply WP.spec_mono
    (ssz_decode_fixed_vec.default_loop.spec inst d toV k hdec s count hc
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

/-- EthLib on a list of fixed-size items, in closed form, up to the decode of each item. -/
theorem deserialize_list_fixed (d : Desc) (w cap : Nat) (hd : d.fixedSize = some w)
    (hw : 0 < w) (l : List Std.U8) (hs : l.length < 2 ^ 32) :
    deserialize (.list d cap) (bytes l) =
      if l.length = 0 then .ok (.seq [])
      else if l.length % w ≠ 0 then .error (.scopeUndivided l.length w)
      else if l.length / w > cap then .error (.overLimit cap (l.length / w))
      else Value.seq <$> deserializeEach d
        ((List.range (l.length / w)).map fun k => bytes ((l.drop (k * w)).take w)) := by
  rw [deserialize]
  simp only [listSlices_eq, bytes_size, hd, bytesPerOffset]
  have h32 : ¬ l.length ≥ 2 ^ (8 * 4) := by norm_num; omega
  have hw0 : (w == 0) = false := by simp; omega
  simp only [h32, ↓reduceIte, hw0, Bool.false_eq_true]
  by_cases h0 : l.length = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    show (Value.seq <$> deserializeEach d []) = _
    rw [deserializeEach_nil]; rfl
  by_cases hm : l.length % w = 0
  swap
  · simp [h0, hm]; rfl
  by_cases hc : l.length / w > cap
  · simp [h0, hm, hc]; rfl
  have h0' : (l.length == 0) = false := by simp [h0]
  simp only [h0', hc, Bool.false_eq_true, ↓reduceIte, h0, hm, ne_eq, not_true_eq_false]
  show Value.seq <$> deserializeEach d _ = Value.seq <$> deserializeEach d _
  congr 2
  apply List.map_congr_left
  intro i _
  have hw' : (i + 1) * w - i * w = w := by rw [Nat.add_mul, Nat.one_mul]; omega
  simp only [bytes_extract, hw']

/-- **`decode_list_with_max` on a fixed-size item**: it agrees with EthLib's `List[d, max]`,
for any fixed-size `T` of `fixed_size` `k > 0` whose `ssz_decode_fixed_vec` agrees, on a whole
number of `k`-byte chunks, with EthLib's decode of each chunk, and every input shorter than
2³² bytes. -/
theorem decode_fixed_list.spec {T : Type} (inst : decode.SszDecode T)
    (d : Desc) (toV : T → Value) (k : Std.Usize) (hd : d.fixedSize = some k.val)
    (hfix : inst.is_fixed_size = ok true) (hk : inst.fixed_size = ok k) (hk0 : 0 < k.val)
    (hvec : ∀ s : Slice Std.U8, s.length % k.val = 0 →
      inst.ssz_decode_fixed_vec s ⦃ r =>
        Agrees (fun v : alloc.vec.Vec T => .seq (v.val.map toV)) r
          (Value.seq <$> deserializeEach d
            ((List.range (s.length / k.val)).map (fun j => bytes (chunk k.val s.val j)))) ⦄)
    (s : Slice Std.U8) (max : Std.Usize) (hs : s.length < 2 ^ 32) :
    decode.decode_list_with_max inst s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec T => .seq (v.val.map toV)) r
        (deserialize (.list d max.val) (bytes s.val)) ⦄ := by
  unfold decode.decode_list_with_max
  have hk0' : k ≠ 0#usize := by intro h; rw [h] at hk0; simp at hk0
  simp only [hfix, hk, hk0', step_simps]
  have hlen := Slice.len_val s
  rw [deserialize_list_fixed d k.val max.val hd hk0 s.val (by simpa using hs)]
  step as ⟨ b, hb ⟩
  by_cases h0 : s.length = 0
  · have hb' : b = true := by simpa [h0] using hb
    have h0' : (↑s : List Std.U8).length = 0 := h0
    simp only [hb', ↓reduceIte, WP.spec_ok, h0', Agrees]
    rfl
  have hb' : b = false := by simpa [h0] using hb
  have h0' : (↑s : List Std.U8).length ≠ 0 := h0
  simp only [hb', Bool.false_eq_true, ↓reduceIte, h0', core.num.Usize.is_multiple_of,
    UScalar.is_multiple_of, bind_ok]
  by_cases hm : s.length % k.val = 0
  · have hm' : (s.len.val % k.val == 0) = true := by simp [hlen, hm]
    have hm'' : ¬ ((↑s : List Std.U8).length % k.val ≠ 0) := by simpa using hm
    simp only [hm', hm'', ↓reduceIte]
    step as ⟨ len, hl ⟩
    have hlv : len.val = (↑s : List Std.U8).length / k.val := by rw [hl, hlen]
    split
    · rename_i hgt
      have hgt' : (↑s : List Std.U8).length / k.val > max.val := by rw [← hlv]; scalar_tac
      simp only [WP.spec_ok, hgt', ↓reduceIte, Agrees]
      rw [← hlv]
      exact ErrMatch.overLimit max len
    · rename_i hle
      have hle' : ¬ ((↑s : List Std.U8).length / k.val > max.val) := by
        rw [← hlv]; scalar_tac
      simp only [hle', ↓reduceIte]
      exact hvec s hm
  · have hm' : (s.len.val % k.val == 0) = false := by simp [hlen, hm]
    have hm'' : (↑s : List Std.U8).length % k.val ≠ 0 := hm
    simp only [hm', Bool.false_eq_true, ↓reduceIte, WP.spec_ok, ne_eq, hm'',
      not_false_eq_true]
    simp only [Agrees]
    have := ErrMatch.undivided k s.len
    rw [hlen] at this
    exact this

/-- **`decode_list_with_max` on an item that keeps the default `ssz_decode_fixed_vec`**: it agrees
with EthLib's `List[d, max]`, for any fixed-size `T` of `fixed_size` `k > 0` whose
`from_ssz_bytes` agrees with EthLib on `k`-byte inputs, and every input shorter than 2³² bytes. -/
theorem decode_fixed_list_default.spec {T : Type} (inst : decode.SszDecode T)
    (d : Desc) (toV : T → Value) (k : Std.Usize) (hd : d.fixedSize = some k.val)
    (hfix : inst.is_fixed_size = ok true) (hk : inst.fixed_size = ok k) (hk0 : 0 < k.val)
    (hdef : inst.ssz_decode_fixed_vec = decode.SszDecode.ssz_decode_fixed_vec.default inst)
    (hdec : ∀ s : Slice Std.U8, s.length = k.val →
      inst.from_ssz_bytes s ⦃ r => Agrees toV r (deserialize d (bytes s.val)) ⦄)
    (s : Slice Std.U8) (max : Std.Usize) (hs : s.length < 2 ^ 32) :
    decode.decode_list_with_max inst s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec T => .seq (v.val.map toV)) r
        (deserialize (.list d max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list.spec inst d toV k hd hfix hk hk0
    (fun s' _ => by rw [hdef]; exact ssz_decode_fixed_vec.default.spec inst d toV k hk hk0 hdec s')
    s max hs

/-! ## Real instances of the default `ssz_fixed_slice_to_vec` -/

/-- **`bool`: slice to `Vec`** (the trait default, with the `bool` slice encode): one byte `0`
or `1` per item. -/
theorem Bool.ssz_fixed_slice_to_vec.spec (items : Slice Bool) :
    Bool.Insts.LibsszEncodeSszEncode.ssz_fixed_slice_to_vec items ⦃ out =>
      bytes out.val = concatParts (items.val.map boolByte) ⦄ :=
  ssz_fixed_slice_to_vec.default.spec Bool.Insts.LibsszEncodeSszEncode boolByte 1#usize rfl
    (fun s b hb => by
      dsimp only [Bool.Insts.LibsszEncodeSszEncode]
      unfold Bool.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice
      simp only [alloc.vec.Vec.reserve, bind_ok]
      exact Bool.encode_loop.spec s b 0#usize (by simp) (by simpa using hb))
    items (by simp)

/-- **`u8`: slice to `Vec`** (the trait default, with the `u8` slice encode): the same bytes. -/
theorem U8.ssz_fixed_slice_to_vec.spec (items : Slice Std.U8) :
    U8.Insts.LibsszEncodeSszEncode.ssz_fixed_slice_to_vec items ⦃ out =>
      bytes out.val = bytes items.val ⦄ := by
  apply WP.spec_mono (ssz_fixed_slice_to_vec.default.spec U8.Insts.LibsszEncodeSszEncode
    (fun x => uintBytes 1 x.val) 1#usize rfl
    (fun s b hb => by
      dsimp only [U8.Insts.LibsszEncodeSszEncode]
      unfold U8.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice
      step as ⟨ b', hb' ⟩
      rw [hb', bytes_append, concatParts_uintBytes_one])
    items (by simp))
  intro out h
  rw [h, concatParts_uintBytes_one]

/-! ## The hypotheses hold for `u64`

The defaults applied to the `u64` methods: the hypotheses of the theorems above are met by a
real instance. -/

example (items : Slice Std.U64) (buf : alloc.vec.Vec Std.U8)
    (hb : buf.length + 8 * items.length ≤ Usize.max) :
    encode.SszEncode.ssz_append_fixed_slice.default U64.Insts.LibsszEncodeSszEncode items buf
      ⦃ buf' => bytes buf'.val = bytes buf.val ++
        concatParts (items.val.map fun x => uintBytes 8 x.val) ⦄ :=
  ssz_append_fixed_slice.default.spec U64.Insts.LibsszEncodeSszEncode
    (fun x => uintBytes 8 x.val) 8#usize rfl (fun x => uintBytes_size 8 x.val)
    (fun x b hb => by
      apply WP.spec_mono (Libssz.Proofs.U64.ssz_append.spec x b hb)
      rintro b' ⟨ enc, he, hb' ⟩
      have hs : serialize Desc.uint64 (.uint x.val) = .ok (uintBytes 8 x.val) := by
        have := x.hBounds
        simp [serialize, Desc.uint64]
        scalar_tac
      rw [hs] at he
      cases he
      exact hb')
    items buf hb

example (s : Slice Std.U8) :
    decode.SszDecode.ssz_decode_fixed_vec.default U64.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec Std.U64 => .seq (v.val.map fun x => .uint x.val)) r
        (Value.seq <$> deserializeEach Desc.uint64
          ((List.range (s.length / 8)).map (fun j => bytes (chunk 8 s.val j)))) ⦄ :=
  ssz_decode_fixed_vec.default.spec U64.Insts.LibsszDecodeSszDecode Desc.uint64
    (fun x => .uint x.val) 8#usize rfl (by decide)
    (fun s' _ => Libssz.Proofs.U64.from_ssz_bytes.spec s') s

end Libssz.Proofs
