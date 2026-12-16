module
public import Libssz.Proofs.Lists
public import Libssz.Proofs.Uint
@[expose] public section

/-!
# Trait defaults and `finish_fixed`, libssz ≡ EthLib

The default bodies of three `SszEncode` and `SszDecode` methods, for any item type whose own
methods meet their specification:

* the default `ssz_append_fixed_slice` appends the items one by one, and
  `ssz_fixed_slice_to_vec` writes them to an empty buffer;
* the default `ssz_write_fixed` overwrites `out` with the encoding of the value;
* the default `ssz_decode_fixed_vec` decodes the input in chunks of `fixed_size` bytes, as
  EthLib decodes each item of a list. It reads only the whole chunks, and its callers check
  first that the length is a multiple of the item size.

`ContainerDecoder::finish_fixed` accepts exactly when the cursor is at the end of the input.

No extracted instance uses the defaults of `ssz_append_fixed_slice` and
`ssz_decode_fixed_vec`: every type in the crate overrides them. A type that keeps them, such as
a `#[ssz(transparent)]` newtype, does not build with the pinned Aeneas: `impl_def` cannot unfold
their loops to resolve the instance. These theorems hold for any such instance.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Ssz
open libssz_codec
open Libssz.Proofs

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
is that of the encoding and `ssz_append` on an empty buffer writes the encoding. -/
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

/-- Chunk `j` of `k` bytes of `l`. -/
def chunkAt (k : Nat) (l : List Std.U8) (j : Nat) : Bytes := bytes ((l.drop (j * k)).take k)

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
          deserializeEach d ((List.range' i.val (count.val - i.val)).map (chunkAt k.val s.val))
            = .ok (tail.map toV)
      | .Err e => ∃ e', deserializeEach d
          ((List.range' i.val (count.val - i.val)).map (chunkAt k.val s.val)) = .error e' ∧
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
    have hchunk : chunkAt k.val s.val i.val = bytes c.val := by rw [chunkAt, hcval]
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
          ((List.range (s.length / k.val)).map (chunkAt k.val s.val))) ⦄ := by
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
          ((List.range (s.length / 8)).map (chunkAt 8 s.val))) ⦄ :=
  ssz_decode_fixed_vec.default.spec U64.Insts.LibsszDecodeSszDecode Desc.uint64
    (fun x => .uint x.val) 8#usize rfl (by decide)
    (fun s' _ => Libssz.Proofs.U64.from_ssz_bytes.spec s') s

end Libssz.Proofs
