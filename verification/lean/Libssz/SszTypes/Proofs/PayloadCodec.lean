module
public import Libssz.SszTypes.Proofs.Payload
public import Libssz.SszTypes.Proofs.Codec
public import Libssz.Proofs.FixedContainers
public import EthLib.Consensus.Containers.Execution

@[expose] public section

/-!
# The encoding of `ExecutionPayload` (capella)

`ExecutionPayload` derives `SszEncode`: `ssz_append` writes the fixed part with
`ContainerEncoder` and then the bodies of its three lists.

* `extra_data`, an `SszList<u8, 32>`;
* `transactions`, a list of byte lists, through the theorem on lists of variable-size items
  (`Libssz/Proofs/VarEncode.lean`);
* `withdrawals`, a list of `Withdrawal`, through the `ssz_append_fixed_slice` that the macro
  writes for `Withdrawal`.

The theorem on lists of fixed-size items holds for any item, and a list of withdrawals is one.
-/

open Aeneas Aeneas.Std Result
open Libssz.Proofs
open EthLib.Serialization.Ssz

namespace Libssz.SszTypes

/-! ## Lists of fixed-size items -/

/-- EthLib on a list of fixed-size items: the concatenation of their encodings. -/
private theorem serialize_list_fixed (d : Desc) (hd : d.isFixed = true) (limit : Nat)
    (vs : List Value) (P : List Bytes) (hP : serializeEach d vs = .ok P) (w : Nat)
    (hw : ∀ p ∈ P, p.size = w) (hl : vs.length ≤ limit) (hsz : w * P.length < 2 ^ 32) :
    serialize (.list d limit) (.seq vs) = .ok (concatParts P) := by
  rw [serialize]
  simp only [hl, ↓reduceIte, serializeSequence, hP]
  show assemble (P.map fun _ => d.isFixed) P = _
  rw [hd, assemble_inline_eq, concatParts_size w _ hw]
  have : ¬ (P.length * w ≥ 2 ^ (8 * bytesPerOffset)) := by
    simp only [bytesPerOffset]; norm_num; rw [Nat.mul_comm]; omega
  simp only [this, ↓reduceIte]

/-- `Vec<T>::ssz_append` appends the EthLib encoding of a list of fixed-size items, for any item
whose `ssz_append_fixed_slice` appends the encodings of the items, each `w` bytes long, where
EthLib encodes each item as that encoding. -/
theorem encode_fixed_list.spec {T : Type} (inst : libssz_codec.encode.SszEncode T)
    (encOf : T → Bytes) (d : Desc) (toV : T → Value) (w : Nat) (hd : d.isFixed = true)
    (hfix : inst.is_fixed_size = ok true) (hw : ∀ x, (encOf x).size = w)
    (hslice : ∀ (s : Slice T) (b : alloc.vec.Vec Std.U8),
      b.length + w * s.length ≤ Usize.max →
      inst.ssz_append_fixed_slice s b ⦃ b' =>
        bytes b'.val = bytes b.val ++ concatParts (s.val.map encOf) ⦄)
    (hser : ∀ x, serialize d (toV x) = .ok (encOf x))
    (v : alloc.vec.Vec T) (buf : alloc.vec.Vec Std.U8) (limit : Nat) (hl : v.length ≤ limit)
    (hsz : w * v.length < 2 ^ 32) (hb : buf.length + w * v.length ≤ Usize.max) :
    libssz_codec.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.ssz_append inst v buf ⦃ buf' =>
      ∃ enc, serialize (.list d limit) (.seq (v.val.map toV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_codec.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [hfix, bind_ok, ↓reduceIte]
  have hd' : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  step with hslice (alloc.vec.Vec.deref v) buf (by simpa [alloc.vec.Vec.deref] using hb)
    as ⟨ buf', hbuf' ⟩
  rw [hd'] at hbuf'
  have hsz' : ∀ p ∈ v.val.map encOf, p.size = w := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨x, _, rfl⟩ := hp
    exact hw x
  refine ⟨_, serialize_list_fixed d hd limit _ _
    (serializeEach_of d toV encOf v.val (fun x _ => hser x)) w hsz' (by simpa using hl)
    (by simpa using hsz), hbuf'⟩

/-! ## `Withdrawal` -/

/-- The descriptor of a withdrawal is EthLib's own. -/
theorem wd_desc : SszType.desc EthLib.Consensus.Withdrawal = .container wdNames wdFields := rfl

/-- What libssz writes for a withdrawal: its four fields, 44 bytes. -/
def wdEnc (x : libssz_types.verif_example.Withdrawal) : Bytes :=
  uintBytes 8 x.index.val ++ uintBytes 8 x.validator_index.val ++ bytes x.address.val ++
    uintBytes 8 x.amount.val

theorem wdEnc_size (x : libssz_types.verif_example.Withdrawal) : (wdEnc x).size = 44 := by
  simp [wdEnc, uintBytes_size]

/-- EthLib encodes a withdrawal as `wdEnc`. -/
theorem Withdrawal.ethlib_encode (x : libssz_types.verif_example.Withdrawal) :
    serialize (.container wdNames wdFields) (wdV x) = .ok (wdEnc x) := by
  have hc : wdEnc x = concatParts [uintBytes 8 x.index.val, uintBytes 8 x.validator_index.val,
      bytes x.address.val, uintBytes 8 x.amount.val] := by
    simp [wdEnc, concatParts, Array.append_assoc]
  rw [wdV, wdFields, hc]
  apply eth_encode_fixed _ _ _ _ rfl
  · rw [serializeFields_cons, U64.ser x.index, ex_ok_bind, serializeFields_cons,
      U64.ser x.validator_index, ex_ok_bind, serializeFields_cons,
      ArrayU8N.ser' 20 20#usize rfl (by decide) x.address, ex_ok_bind, serializeFields_cons,
      U64.ser x.amount, ex_ok_bind, serializeFields_nil]
    rfl
  · rw [← hc, wdEnc_size]; omega

theorem Withdrawal.is_fixed_size :
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.is_fixed_size = ok true := by
  simp [libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size]

private theorem Withdrawal.has_write_fixed :
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      ok true := by
  simp [libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed]

private theorem Withdrawal.fixed_size :
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.fixed_size =
      ok 44#usize := by
  simp only [libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.fixed_size,
    Withdrawal.is_fixed_size, libssz_types.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

/-- `ssz_write_fixed` of `Withdrawal` overwrites a 44-byte segment with `wdEnc x`. -/
private theorem Withdrawal.ssz_write_fixed.bytes_spec (x : libssz_types.verif_example.Withdrawal)
    (out : Slice Std.U8) (h : out.length = 44) :
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out
      ⦃ out' => bytes out'.val = wdEnc x ⦄ := by
  unfold libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.ssz_write_fixed
  simp only [Withdrawal.has_write_fixed, libssz_types.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok, ↓reduceIte]
  step with core.slice.Slice.split_at_mut.spec
    as ⟨ a1, r1, back1, hal1, hrl1, hav1, hrv1, hback1 ⟩
  step with U64.ssz_write_fixed.bytes_spec x.index a1 (by scalar_tac) as ⟨ c1, hc1 ⟩
  have hcl1 : c1.length = 8 := by rw [slice_len_of_bytes hc1]; simp [uintBytes_size]
  step with core.slice.Slice.split_at_mut.spec
    as ⟨ a2, r2, back2, hal2, hrl2, hav2, hrv2, hback2 ⟩
  step with U64.ssz_write_fixed.bytes_spec x.validator_index a2 (by scalar_tac) as ⟨ c2, hc2 ⟩
  have hcl2 : c2.length = 8 := by rw [slice_len_of_bytes hc2]; simp [uintBytes_size]
  step with core.slice.Slice.split_at_mut.spec
    as ⟨ a3, r3, back3, hal3, hrl3, hav3, hrv3, hback3 ⟩
  step with ArrayU8N.wr 20#usize (by simp) x.address a3 (by scalar_tac) as ⟨ c3, hc3 ⟩
  have hcl3 : c3.length = 20 := by rw [slice_len_of_bytes hc3]; simp
  step with U64.ssz_write_fixed.bytes_spec x.amount r3 (by scalar_tac) as ⟨ c4, hc4 ⟩
  have hcl4 : c4.length = 8 := by rw [slice_len_of_bytes hc4]; simp [uintBytes_size]
  have e3 := hback3 c3 c4 (by scalar_tac) (by scalar_tac)
  have e2 := hback2 c2 (back3 (c3, c4)) (by scalar_tac) (by scalar_tac)
  have e1 := hback1 c1 (back2 (c2, back3 (c3, c4))) (by scalar_tac) (by scalar_tac)
  rw [e1.1, bytes_append, hc1, e2.1, bytes_append, hc2, e3.1, bytes_append, hc3, hc4, wdEnc]
  simp only [Array.append_assoc]

/-- `Withdrawal::ssz_append` appends `wdEnc x`. -/
theorem Withdrawal.ssz_append.bytes_spec (x : libssz_types.verif_example.Withdrawal)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 44 ≤ Usize.max) :
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.ssz_append x buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ wdEnc x ⦄ := by
  unfold libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [Withdrawal.has_write_fixed, Withdrawal.fixed_size, bind_ok, ↓reduceIte]
  exact append_via_write_fixed _ x (wdEnc x) 44#usize buf (wdEnc_size x)
    (fun out ho => Withdrawal.ssz_write_fixed.bytes_spec x out ho) h

private theorem wdEnc_concat_size (l : List libssz_types.verif_example.Withdrawal) :
    (concatParts (l.map wdEnc)).size = 44 * l.length := by
  rw [concatParts_size 44 _ (by
    simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact wdEnc_size x)]
  simp [Nat.mul_comm]

/-- The inner loop of the chunked path: writes items `i + j, …, i + m - 1` into their segments
of the zone grown by the outer loop. -/
private theorem wd_inner.spec (items : Slice libssz_types.verif_example.Withdrawal)
    (buf : alloc.vec.Vec Std.U8) (i m start j : Std.Usize) (L W R : List Std.U8)
    (hbuf : buf.val = L ++ W ++ R) (hL : L.length = start.val)
    (hW : bytes W = concatParts (((items.val.drop i.val).take j.val).map wdEnc))
    (hR : R.length = 44 * (m.val - j.val)) (hj : j.val ≤ m.val)
    (him : i.val + m.val ≤ items.length) (hmax : start.val + 44 * m.val ≤ Usize.max) :
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice_loop0_loop0
      items buf 44#usize i m start j ⦃ buf' =>
      bytes buf'.val =
        bytes L ++ concatParts (((items.val.drop i.val).take m.val).map wdEnc) ⦄ := by
  unfold
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice_loop0_loop0
  have hWl : W.length = 44 * j.val := by
    have := congrArg Array.size hW
    rw [bytes_size, wdEnc_concat_size] at this
    rw [this]; simp only [Slice.length] at him; simp; omega
  have hbl : buf.length = start.val + 44 * m.val := by
    simp only [alloc.vec.Vec.length, hbuf, List.length_append, hL, hWl, hR]
    have : 44 * j.val + 44 * (m.val - j.val) = 44 * m.val := by omega
    omega
  spec_split
  · step as ⟨ i0, hi0 ⟩
    step as ⟨ at', hat ⟩
    step as ⟨ i1, hi1 ⟩
    step as ⟨ w, hw ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ s, back, hs, hsl, hback ⟩
    step with Withdrawal.ssz_write_fixed.bytes_spec w s (by scalar_tac) as ⟨ s1, hs1 ⟩
    step as ⟨ j1, hj1 ⟩
    have hs1l : s1.val.length = 44 := by
      have := slice_len_of_bytes hs1; simpa [wdEnc_size] using this
    apply wd_inner.spec items _ i m start j1 L (W ++ s1.val) (R.drop 44) ?_ hL ?_ ?_ (by scalar_tac)
      him hmax
    · rw [hback, vec_setSlice_val, hbuf, show at'.val = (L ++ W).length by
        simp only [List.length_append, hL, hWl]; scalar_tac, setSlice!_append _ _ _ (by
        rw [hs1l, hR]; scalar_tac), hs1l]
      simp only [List.append_assoc]
    · have hlt : j.val < (items.val.drop i.val).length := by
        simp only [List.length_drop]; simp only [Slice.length] at him; scalar_tac
      rw [bytes_append, hW, hs1, hj1, List.take_succ_eq_append_getElem hlt, List.map_append,
        concatParts_append]
      simp only [List.getElem_drop, List.map_cons, List.map_nil, concatParts, Array.append_empty]
      rw [hw]
      congr 3
    · simp only [List.length_drop, hR]; scalar_tac
  · have hjm : j.val = m.val := by scalar_tac
    have hR0 : R = [] := by apply List.eq_nil_of_length_eq_zero; rw [hR, hjm]; simp
    rw [WP.spec_ok, hbuf, hR0, List.append_nil, bytes_append, hW, hjm]
termination_by m.val - j.val
decreasing_by scalar_decr_tac

/-- The outer loop of the chunked path: grows the buffer by the next chunk of at most `per`
items and writes them in place. -/
private theorem wd_outer.spec (items : Slice libssz_types.verif_example.Withdrawal)
    (buf : alloc.vec.Vec Std.U8) (per i : Std.Usize) (hper : 0 < per.val)
    (hi : i.val ≤ items.length) (hb : buf.length + 44 * (items.length - i.val) ≤ Usize.max) :
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice_loop0
      items buf 44#usize per i ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts ((items.val.drop i.val).map wdEnc) ⦄ := by
  unfold
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice_loop0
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
    step as ⟨ i3, hi3 ⟩
    step as ⟨ i4, hi4 ⟩
    step with alloc.vec.Vec.resize_spec as ⟨ b1, hb1 ⟩
    have hb1v : b1.val = buf.val ++ [] ++ List.replicate (44 * m.val) 255#u8 := by
      rw [hb1, resize_grow _ _ _ (by simp only [alloc.vec.Vec.length] at *; scalar_tac)]
      simp only [List.append_nil]
      congr 2; simp only [alloc.vec.Vec.length] at *; scalar_tac
    step with wd_inner.spec items b1 i m buf.len 0#usize buf.val [] _ hb1v hbl.symm (by
      simp [bytes, concatParts]) (by simp) (by simp) (by scalar_tac) (by scalar_tac)
      as ⟨ b2, hb2 ⟩
    step as ⟨ i5, hi5 ⟩
    have hb2l : b2.length = buf.length + 44 * m.val := by
      have := congrArg Array.size hb2
      rw [bytes_size, Array.size_append, bytes_size, wdEnc_concat_size] at this
      simp only [alloc.vec.Vec.length, this, List.length_take, List.length_drop]
      simp only [Slice.length] at hm1
      omega
    apply WP.spec_mono (wd_outer.spec items b2 per i5 hper (by scalar_tac) (by
      rw [hb2l]; simp only [Slice.length] at hm1 hb ⊢; scalar_tac))
    intro b' h
    rw [h, hb2, Array.append_assoc, ← concatParts_append, ← List.map_append, hi5,
      ← List.drop_drop, List.take_append_drop]
  · have hil : i.val = items.length := by scalar_tac
    rw [WP.spec_ok, hil, List.drop_eq_nil_of_le (by simp [Slice.length])]
    simp [concatParts]
termination_by items.length - i.val
decreasing_by scalar_decr_tac

/-- `Withdrawal::ssz_append_fixed_slice` appends the encodings of the withdrawals, one after the
other. -/
theorem Withdrawal.ssz_append_fixed_slice.spec (s : Slice libssz_types.verif_example.Withdrawal)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 44 * s.length ≤ Usize.max) :
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice s buf
      ⦃ buf' => bytes buf'.val = bytes buf.val ++ concatParts (s.val.map wdEnc) ⦄ := by
  unfold libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice
  simp only [Withdrawal.fixed_size, Withdrawal.has_write_fixed, libssz_types.alloc.vec.Vec.reserve,
    alloc.vec.Vec.reserve, bind_ok, ↓reduceIte]
  step as ⟨ n, hn ⟩
  have hper : (if 44#usize = 0#usize then ok 1#usize else if 44#usize >= 1024#usize then ok 1#usize
      else 1024#usize / 44#usize) = ok 23#usize := by
    simp only [show ¬ (44#usize = 0#usize) by decide, show ¬ (44#usize ≥ 1024#usize) by decide,
      ↓reduceIte]
    rfl
  simp only [hper, bind_ok]
  exact WP.spec_mono (wd_outer.spec s buf 23#usize 0#usize (by decide) (by simp) (by simpa using h))
    (fun b' hb' => by simpa using hb')

/-- **`Withdrawal` encode ≡ EthLib.** -/
theorem Withdrawal.encode.agrees (x : libssz_types.verif_example.Withdrawal)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 44 ≤ Usize.max) :
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode.ssz_append x buf ⦃ buf' =>
      ∃ enc, serialize (.container wdNames wdFields) (wdV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  apply WP.spec_mono (Withdrawal.ssz_append.bytes_spec x buf h)
  intro b' hb'
  exact ⟨_, Withdrawal.ethlib_encode x, hb'⟩

/-- **A list of withdrawals**: `Vec<Withdrawal>::ssz_append` appends the EthLib encoding. -/
theorem VecWd.encode.agrees (v : alloc.vec.Vec libssz_types.verif_example.Withdrawal)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length ≤ 16)
    (hb : buf.length + 44 * v.length ≤ Usize.max) :
    libssz_codec.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.list (.container wdNames wdFields) 16) (.seq (v.val.map wdV)) =
          .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  encode_fixed_list.spec _ wdEnc _ wdV 44 rfl Withdrawal.is_fixed_size wdEnc_size
    (fun s b h => Withdrawal.ssz_append_fixed_slice.spec s b h) Withdrawal.ethlib_encode
    v buf 16 hl (by omega) hb

/-! ## `ExecutionPayload` -/

/-- The descriptor of the payload of capella, with mainnet sizes, is EthLib's own. -/
theorem ep_desc : SszType.desc (EthLib.Consensus.ExecutionPayload
    EthLib.Consensus.Preset.mainnet .shapella) = .container epNames epFields := rfl

/-- What libssz writes for an execution payload: the 512-byte fixed part (when `logs_bloom` has
256 bytes), with the offsets of `extra_data`, `transactions` and `withdrawals`, then the bodies
of these three lists. -/
def epEnc (x : libssz_types.verif_example.ExecutionPayload) : Bytes :=
  let pe := bytes x.extra_data.val
  let pt := varLayout (x.transactions.val.map fun t => bytes t.val)
  let pw := concatParts (x.withdrawals.val.map wdEnc)
  bytes x.parent_hash.val ++ bytes x.fee_recipient.val ++ bytes x.state_root.val ++
    bytes x.receipts_root.val ++ bytes x.logs_bloom.val ++ bytes x.prev_randao.val ++
    uintBytes 8 x.block_number.val ++ uintBytes 8 x.gas_limit.val ++
    uintBytes 8 x.gas_used.val ++ uintBytes 8 x.timestamp.val ++ uintBytes 4 512 ++
    bytes x.base_fee_per_gas.val ++ bytes x.block_hash.val ++ uintBytes 4 (512 + pe.size) ++
    uintBytes 4 (512 + pe.size + pt.size) ++ pe ++ pt ++ pw

theorem epEnc_size (x : libssz_types.verif_example.ExecutionPayload)
    (hlb : x.logs_bloom.length = 256) :
    (epEnc x).size = 512 + x.extra_data.length +
      (varLayout (x.transactions.val.map fun t => bytes t.val)).size +
      44 * x.withdrawals.length := by
  have hb : (bytes x.logs_bloom.val).size = 256 := by rw [bytes_size]; exact hlb
  simp only [epEnc, Array.size_append, bytes_size, uintBytes_size, wdEnc_concat_size] at hb ⊢
  simp only [alloc.vec.Vec.length] at hlb ⊢
  simp [hlb]

/-! ### The fields of `ExecutionPayload` -/

private theorem U8.wr (x : Std.U8) (out : Slice Std.U8) (h : out.length = 1) :
    libssz_codec.U8.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out ⦃ out' =>
      bytes out'.val = #[byte x] ⦄ := by
  apply WP.spec_mono (U8.ssz_write_fixed.spec x out h)
  rintro out' ⟨enc, henc, hb⟩
  have : serialize Desc.uint8 (.uint x.val) = .ok (uintBytes 1 x.val) := by
    have := x.hBounds
    simp [serialize, Desc.uint8]
    scalar_tac
  rw [this] at henc
  cases henc
  rw [hb, uintBytes_one]

/-- The loop of `SszVector<u8, N>::ssz_write_fixed`: writes one byte per iteration. -/
private theorem SszVectorU8.write_loop {N : Std.Usize}
    (v : libssz_types.vector.SszVector Std.U8 N) (out : Slice Std.U8) (i : Std.Usize)
    (hl : out.length = v.length) (hi : i.val ≤ v.length)
    (hpre : (out.val.map byte).take i.val = (v.val.map byte).take i.val) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_write_fixed_loop
      libssz_types.U8.Insts.LibsszEncodeSszEncode v out 1#usize i ⦃ out' =>
      bytes out'.val = bytes v.val ⦄ := by
  unfold libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_write_fixed_loop
  simp only [step_simps]
  spec_split
  · have hlt : i.val < v.val.length := by scalar_tac
    step as ⟨ st, hst ⟩
    step as ⟨ t, ht ⟩
    step as ⟨ e, he ⟩
    step as ⟨ s, back, hs, hsl, hback ⟩
    step with U8.wr t s (by scalar_tac) as ⟨ s1, hencv ⟩
    step as ⟨ i3, hi3 ⟩
    have hs1v : s1.val.map byte = [byte t] := by
      have := congrArg Array.toList hencv
      simpa [bytes] using this
    have hs1l : s1.val.length = 1 := by
      have := congrArg List.length hs1v; simpa using this
    apply SszVectorU8.write_loop v _ i3 (by simp [hback, hl]) (by scalar_tac)
    have hstv : st.val = i.val := by scalar_tac
    have hle : i.val + s1.val.length ≤ out.val.length := by
      rw [hs1l]; simp only [Slice.length, alloc.vec.Vec.length] at hl; omega
    have hle' : i.val + [byte t].length ≤ (out.val.map byte).length := by
      simpa [hs1l] using hle
    rw [hback, Slice.setSlice!_val, hstv, map_setSlice! _ _ _ _ hle, hs1v,
      setSlice!_eq _ _ _ hle', hi3, List.take_left' (by simp; omega), hpre, List.take_add_one]
    simp [List.getElem?_eq_getElem hlt, ht]
  · have hiv : i.val = v.length := by scalar_tac
    simp only [WP.spec_ok]
    rw [hiv, List.take_of_length_le (by simp only [Slice.length] at hl; simp [hl]),
      List.take_of_length_le (by simp [alloc.vec.Vec.length])] at hpre
    simp [bytes, hpre]
termination_by v.length - i.val
decreasing_by scalar_decr_tac

/-- `SszVector<u8, N>::ssz_write_fixed` writes the bytes of the vector. -/
private theorem SszVectorU8.write_spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector Std.U8 N) (out : Slice Std.U8)
    (hl : out.length = v.length) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_write_fixed
      libssz_types.U8.Insts.LibsszEncodeSszEncode v out ⦃ out' =>
      bytes out'.val = bytes v.val ⦄ := by
  unfold libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_write_fixed
  have h1 : libssz_types.U8.Insts.LibsszEncodeSszEncode.fixed_size = ok 1#usize := rfl
  have h2 : libssz_types.U8.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed = ok true := rfl
  simp only [h1, h2, bind_ok, ↓reduceIte, show (1#usize != 0#usize) = true by decide]
  exact SszVectorU8.write_loop v out 0#usize hl (by simp) (by simp)

/-- `SszList<u8, N>::ssz_append` appends the bytes of the list. -/
private theorem SszListU8.bytes_spec {N : Std.Usize} (l : libssz_types.list.SszList Std.U8 N)
    (b : alloc.vec.Vec Std.U8) (h : b.length + (bytes l.val).size ≤ Usize.max) :
    (libssz_types.list.SszList.Insts.LibsszEncodeSszEncode N
      libssz_types.U8.Insts.LibsszEncodeSszEncode).ssz_append l b ⦃ b' =>
      bytes b'.val = bytes b.val ++ bytes l.val ⦄ := by
  show libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append _ l b ⦃ _ ⦄
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
  refine WP.spec_mono (VecU8.ssz_append.bytes_spec l b
    (by rw [u8sBytes_size]; simpa using h)) ?_
  intro b' hb'
  rw [hb', u8sBytes, concatParts_uintBytes_one]

/-- `SszList<SszList<u8, M>, N>::ssz_append` appends the offset table and the bodies. -/
private theorem SszListByteList.bytes_spec {M N : Std.Usize}
    (l : libssz_types.list.SszList (libssz_types.list.SszList Std.U8 M) N)
    (b : alloc.vec.Vec Std.U8)
    (h : b.length + (varLayout (l.val.map fun t => bytes t.val)).size ≤ Usize.max) :
    (libssz_types.list.SszList.Insts.LibsszEncodeSszEncode N
      (libssz_types.list.SszList.Insts.LibsszEncodeSszEncode M
        libssz_types.U8.Insts.LibsszEncodeSszEncode)).ssz_append l b ⦃ b' =>
      bytes b'.val = bytes b.val ++ varLayout (l.val.map fun t => bytes t.val) ⦄ := by
  show libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append _ l b ⦃ _ ⦄
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
  rw [varLayout_size] at h
  exact vec_var_ssz_append.spec _ (fun t : libssz_types.list.SszList Std.U8 M => bytes t.val) rfl
    (SszListU8.bytes_spec (N := M)) l b
    (by simp only [alloc.vec.Vec.length, List.length_map] at h ⊢; omega)

/-- `SszList<Withdrawal, N>::ssz_append` appends the encodings of the withdrawals. -/
private theorem SszListWd.bytes_spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.Withdrawal N)
    (b : alloc.vec.Vec Std.U8) (h : b.length + (concatParts (l.val.map wdEnc)).size ≤ Usize.max) :
    (libssz_types.list.SszList.Insts.LibsszEncodeSszEncode N
      libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode).ssz_append l b ⦃ b' =>
      bytes b'.val = bytes b.val ++ concatParts (l.val.map wdEnc) ⦄ := by
  show libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append _ l b ⦃ _ ⦄
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
    libssz_types.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.ssz_append
    libssz_codec.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [Withdrawal.is_fixed_size, bind_ok, ↓reduceIte]
  rw [wdEnc_concat_size] at h
  have hd : (alloc.vec.Vec.deref l).val = l.val := by simp [alloc.vec.Vec.deref]
  have := Withdrawal.ssz_append_fixed_slice.spec (alloc.vec.Vec.deref l) b
    (by simpa [alloc.vec.Vec.deref] using h)
  rw [hd] at this
  exact this

/-! ### `encoded_len` -/

private theorem SszListU8.encoded_len {N : Std.Usize} (l : libssz_types.list.SszList Std.U8 N) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.encoded_len
      libssz_types.U8.Insts.LibsszEncodeSszEncode l ⦃ n => n.val = l.length ⦄ := by
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.encoded_len
    libssz_types.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.encoded_len
    libssz_codec.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.encoded_len
  have h1 : libssz_types.U8.Insts.LibsszEncodeSszEncode.fixed_size = ok 1#usize := rfl
  have h2 : libssz_types.U8.Insts.LibsszEncodeSszEncode.is_fixed_size = ok true := rfl
  simp only [h1, h2, bind_ok, ↓reduceIte]
  step as ⟨ n, hn ⟩
  scalar_tac

private theorem txs_len_loop {M : Std.Usize}
    (v : alloc.vec.Vec (libssz_types.list.SszList Std.U8 M)) (data i : Std.Usize)
    (hi : i.val ≤ v.length)
    (h : data.val + (concatParts ((v.val.drop i.val).map fun t => bytes t.val)).size ≤
      Usize.max) :
    libssz_codec.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.encoded_len_loop
      (libssz_types.list.SszList.Insts.LibsszEncodeSszEncode M
        libssz_types.U8.Insts.LibsszEncodeSszEncode) v data i ⦃ n =>
      n.val = data.val + (concatParts ((v.val.drop i.val).map fun t => bytes t.val)).size ⦄ := by
  unfold libssz_codec.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.encoded_len_loop
  simp only [step_simps]
  spec_split
  · have hlt : i.val < v.val.length := by scalar_tac
    have hd : v.val.drop i.val = v.val[i.val] :: v.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hd, List.map_cons, concatParts, Array.size_append, bytes_size] at h
    step as ⟨ t, ht ⟩
    step with SszListU8.encoded_len t as ⟨ n, hn ⟩
    step as ⟨ d1, hd1 ⟩
    step as ⟨ i3, hi3 ⟩
    apply WP.spec_mono (txs_len_loop v d1 i3 (by scalar_tac) (by
      rw [hd1, hn, hi3, ht]; simp only [alloc.vec.Vec.length]; omega))
    intro r hr
    rw [hr, hd, List.map_cons, concatParts, Array.size_append, bytes_size, hd1, hn, hi3, ht]
    simp only [alloc.vec.Vec.length]; omega
  · have hiv : i.val = v.length := by scalar_tac
    rw [WP.spec_ok, hiv, List.drop_eq_nil_of_le (by simp [alloc.vec.Vec.length])]
    simp [concatParts]
termination_by v.length - i.val
decreasing_by scalar_decr_tac

private theorem SszListByteList.encoded_len {M N : Std.Usize}
    (l : libssz_types.list.SszList (libssz_types.list.SszList Std.U8 M) N)
    (h : (varLayout (l.val.map fun t => bytes t.val)).size ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.encoded_len
      (libssz_types.list.SszList.Insts.LibsszEncodeSszEncode M
        libssz_types.U8.Insts.LibsszEncodeSszEncode) l ⦃ n =>
      n.val = (varLayout (l.val.map fun t => bytes t.val)).size ⦄ := by
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.encoded_len
    libssz_types.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.encoded_len
    libssz_codec.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.encoded_len
  rw [varLayout_size, List.length_map] at h ⊢
  simp only [libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.is_fixed_size, bind_ok,
    Bool.false_eq_true, ↓reduceIte, libssz_codec.BYTES_PER_LENGTH_OFFSET]
  step as ⟨ o, ho ⟩
  step with txs_len_loop l 0#usize 0#usize (by simp) (by simp; omega) as ⟨ d, hd ⟩
  simp only [List.drop_zero] at hd
  have hlen : (alloc.vec.Vec.len l).val = l.val.length := by simp
  step as ⟨ n, hn ⟩
  all_goals scalar_tac

private theorem SszListWd.encoded_len {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.Withdrawal N)
    (h : 44 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.encoded_len
      libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode l ⦃ n =>
      n.val = 44 * l.length ⦄ := by
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.encoded_len
    libssz_types.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.encoded_len
    libssz_codec.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.encoded_len
  simp only [Withdrawal.is_fixed_size, Withdrawal.fixed_size, bind_ok, ↓reduceIte]
  step as ⟨ n, hn ⟩
  scalar_tac

private theorem ExecutionPayload.encoded_len.spec (p : libssz_types.verif_example.ExecutionPayload)
    (h : 512 + p.extra_data.length +
      (varLayout (p.transactions.val.map fun t => bytes t.val)).size +
      44 * p.withdrawals.length ≤ Usize.max) :
    libssz_types.verif_example.ExecutionPayload.Insts.LibsszEncodeSszEncode.encoded_len p
      ⦃ _ => True ⦄ := by
  unfold libssz_types.verif_example.ExecutionPayload.Insts.LibsszEncodeSszEncode.encoded_len
  simp only [libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U8.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.U8.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.is_fixed_size,
    bind_ok, ↓reduceIte, Bool.false_eq_true]
  step*
  step with SszListU8.encoded_len p.extra_data as ⟨ e1, he1 ⟩
  step as ⟨ e2, he2 ⟩
  step as ⟨ e3, he3 ⟩
  step as ⟨ e4, he4 ⟩
  step as ⟨ e5, he5 ⟩
  step with SszListByteList.encoded_len p.transactions (by omega) as ⟨ e6, he6 ⟩
  step as ⟨ e7, he7 ⟩
  step as ⟨ e8, he8 ⟩
  step with SszListWd.encoded_len p.withdrawals (by omega) as ⟨ e9, he9 ⟩
  step as ⟨ e10, he10 ⟩
  step as ⟨ e11, he11 ⟩

/-- A field `[u8; N]` of the fixed part, written in place. -/
private theorem ArrayU8N.append_fixed (N : Std.Usize) (hN : N.val < 2 ^ 32)
    (ce : libssz_codec.encode.ContainerEncoder) (a : Std.Array Std.U8 N) (L0 : List UInt8) (F : Nat)
    (head body : List UInt8) (hinv : EncInv ce L0 F head body)
    (hfit : head.length + (bytes a.val).size ≤ F) :
    libssz_codec.encode.ContainerEncoder.append_fixed
      (libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode N) ce a ⦃ ce' back =>
      EncInv ce' L0 F (head ++ (bytes a.val).toList) body ∧ ∀ c, (back c).buf = c.buf ⦄ :=
  append_fixed.spec_write _ (fun a : Std.Array Std.U8 N => bytes a.val) N rfl rfl ce a L0 F head
    body (by simp) (fun out ho => ArrayU8N.wr N hN a out ho) hinv hfit

/-- A field `u64` of the fixed part, written in place. -/
private theorem U64.append_fixed (ce : libssz_codec.encode.ContainerEncoder) (a : Std.U64)
    (L0 : List UInt8) (F : Nat) (head body : List UInt8) (hinv : EncInv ce L0 F head body)
    (hfit : head.length + (uintBytes 8 a.val).size ≤ F) :
    libssz_codec.encode.ContainerEncoder.append_fixed libssz_types.U64.Insts.LibsszEncodeSszEncode
      ce a ⦃ ce' back =>
      EncInv ce' L0 F (head ++ (uintBytes 8 a.val).toList) body ∧
        ∀ c, (back c).buf = c.buf ⦄ :=
  append_fixed.spec_write _ (fun a : Std.U64 => uintBytes 8 a.val) 8#usize rfl rfl ce a L0 F head
    body (uintBytes_size _ _) (fun out ho => U64.ssz_write_fixed.bytes_spec a out ho) hinv hfit

/-- **`ExecutionPayload::ssz_append`** appends `epEnc x`, for any list lengths. Offsets past 2³²
are truncated, as `uintBytes 4` truncates them. -/
theorem ExecutionPayload.ssz_append.bytes_spec (x : libssz_types.verif_example.ExecutionPayload)
    (hlb : x.logs_bloom.length = 256) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + (epEnc x).size ≤ Usize.max) :
    libssz_types.verif_example.ExecutionPayload.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => bytes buf'.val = bytes buf.val ++ epEnc x ⦄ := by
  have hsize := epEnc_size x hlb
  unfold libssz_types.verif_example.ExecutionPayload.Insts.LibsszEncodeSszEncode.ssz_append
    libssz_types.verif_example.ExecutionPayload.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed
    libssz_types.verif_example.ExecutionPayload.Insts.LibsszEncodeSszEncode.is_fixed_size
  simp only [libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    libssz_codec.U8.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.U8.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.encode.SszEncode.ssz_has_write_fixed.default,
    libssz_codec.U8.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed, ite_self,
    bind_ok, ↓reduceIte, Bool.false_eq_true]
  simp only [libssz_types.libssz.encode.ContainerEncoder.with_capacity,
    libssz.encode.ContainerEncoder.with_capacity,
    libssz_types.libssz.encode.ContainerEncoder.append_fixed,
    libssz.encode.ContainerEncoder.append_fixed,
    libssz_types.libssz.encode.ContainerEncoder.append_variable,
    libssz.encode.ContainerEncoder.append_variable,
    libssz_types.libssz.encode.ContainerEncoder.finalize,
    libssz.encode.ContainerEncoder.finalize]
  have hvfs : (libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode 256#usize
      libssz_types.U8.Insts.LibsszEncodeSszEncode).fixed_size = ok 256#usize := by
    apply ok_of_spec
    simp only [libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.fixed_size,
      libssz_codec.U8.Insts.LibsszEncodeSszEncode.is_fixed_size,
      libssz_codec.U8.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok, ↓reduceIte]
    step*
  step*
  step with ExecutionPayload.encoded_len.spec x (by omega) as ⟨ tot ⟩
  step with with_capacity.spec buf fixed_part_len tot (by scalar_tac)
    as ⟨ e0, back0, hinv0, hback0 ⟩
  rw [show fixed_part_len.val = 512 by scalar_tac] at hinv0
  step with ArrayU8N.append_fixed 32#usize (by decide) _ x.parent_hash _ 512 _ _ hinv0 (by simp)
    as ⟨ e1, bk1, hinv1, hbk1 ⟩
  step with ArrayU8N.append_fixed 20#usize (by decide) _ x.fee_recipient _ 512 _ _ hinv1 (by simp)
    as ⟨ e2, bk2, hinv2, hbk2 ⟩
  step with ArrayU8N.append_fixed 32#usize (by decide) _ x.state_root _ 512 _ _ hinv2 (by simp)
    as ⟨ e3, bk3, hinv3, hbk3 ⟩
  step with ArrayU8N.append_fixed 32#usize (by decide) _ x.receipts_root _ 512 _ _ hinv3 (by simp)
    as ⟨ e4, bk4, hinv4, hbk4 ⟩
  step with append_fixed.spec_write _ (fun v : libssz_types.vector.SszVector Std.U8 256#usize =>
      bytes v.val) 256#usize hvfs rfl _ x.logs_bloom _ 512 _ _ (by rw [bytes_size]; exact hlb)
    (fun out ho => SszVectorU8.write_spec x.logs_bloom out (by rw [ho, hlb]; rfl)) hinv4
    (by simp [hlb]) as ⟨ e5, bk5, hinv5, hbk5 ⟩
  step with ArrayU8N.append_fixed 32#usize (by decide) _ x.prev_randao _ 512 _ _ hinv5
    (by simp [hlb]) as ⟨ e6, bk6, hinv6, hbk6 ⟩
  step with U64.append_fixed _ x.block_number _ 512 _ _ hinv6 (by simp [uintBytes_size, hlb])
    as ⟨ e7, bk7, hinv7, hbk7 ⟩
  step with U64.append_fixed _ x.gas_limit _ 512 _ _ hinv7 (by simp [uintBytes_size, hlb])
    as ⟨ e8, bk8, hinv8, hbk8 ⟩
  step with U64.append_fixed _ x.gas_used _ 512 _ _ hinv8 (by simp [uintBytes_size, hlb])
    as ⟨ e9, bk9, hinv9, hbk9 ⟩
  step with U64.append_fixed _ x.timestamp _ 512 _ _ hinv9 (by simp [uintBytes_size, hlb])
    as ⟨ e10, bk10, hinv10, hbk10 ⟩
  step with append_variable.spec _ _ (SszListU8.bytes_spec (N := 32#usize)) _ x.extra_data _ 512
    _ _ hinv10 (by simp [uintBytes_size, hlb])
    (by rw [hinv10.length]; simp [varLayout_size] at h hsize ⊢; omega)
    as ⟨ e11, bk11, hinv11, hbk11 ⟩
  step with ArrayU8N.append_fixed 32#usize (by decide) _ x.base_fee_per_gas _ 512 _ _ hinv11
    (by simp [uintBytes_size, hlb]) as ⟨ e12, bk12, hinv12, hbk12 ⟩
  step with ArrayU8N.append_fixed 32#usize (by decide) _ x.block_hash _ 512 _ _ hinv12
    (by simp [uintBytes_size, hlb]) as ⟨ e13, bk13, hinv13, hbk13 ⟩
  step with append_variable.spec _ _
    (SszListByteList.bytes_spec (M := 1073741824#usize) (N := 1048576#usize)) _ x.transactions _
    512 _ _ hinv13 (by simp [uintBytes_size, hlb])
    (by rw [hinv13.length]; simp [varLayout_size] at h hsize ⊢; omega)
    as ⟨ e14, bk14, hinv14, hbk14 ⟩
  step with append_variable.spec _ _ (SszListWd.bytes_spec (N := 16#usize)) _ x.withdrawals _ 512
    _ _ hinv14 (by simp [uintBytes_size, hlb])
    (by rw [hinv14.length]; simp [varLayout_size, wdEnc_concat_size] at h hsize ⊢; omega)
    as ⟨ e15, bk15, hinv15, hbk15 ⟩
  step with finalize.spec _ _ 512 _ _ hinv15 (by simp [uintBytes_size, hlb]) as ⟨ ce, hce ⟩
  simp only [hback0, hbk1, hbk2, hbk3, hbk4, hbk5, hbk6, hbk7, hbk8, hbk9, hbk10, hbk11, hbk12,
    hbk13, hbk14, hbk15]
  apply Array.toList_inj.mp
  simp only [bytes, Array.toList_append, hce, epEnc, List.toList_toArray]
  simp [Nat.add_assoc]

private theorem byteList_ser (limit : Nat) (d : Bytes) (hl : d.size ≤ limit)
    (h32 : d.size < 2 ^ 32) : serialize (.byteList limit) (.bytes d) = .ok d := by
  have h1 : ¬ (d.size > limit) := by omega
  have h2 : ¬ (d.size ≥ 2 ^ (8 * bytesPerOffset)) := by simp only [bytesPerOffset]; omega
  simp only [serialize, h1, h2, ↓reduceIte]
  rfl

/-- What EthLib gives for an execution payload within its limits: `epEnc x`, if it is shorter
than 2³² bytes. -/
theorem ExecutionPayload.ethlib_encode (x : libssz_types.verif_example.ExecutionPayload)
    (hlb : x.logs_bloom.length = 256) (hed : x.extra_data.length ≤ 32)
    (htx : x.transactions.length ≤ 1048576)
    (htxs : ∀ t ∈ x.transactions.val, t.length ≤ 1073741824)
    (hwd : x.withdrawals.length ≤ 16) (hsz : (epEnc x).size < 2 ^ 32) :
    serialize (.container epNames epFields) (epV x) = .ok (epEnc x) := by
  have hsize := epEnc_size x hlb
  have hb32 := fun a : Std.Array Std.U8 32#usize => ArrayU8N.ser' 32 32#usize rfl (by decide) a
  have hb20 := ArrayU8N.ser' 20 20#usize rfl (by decide) x.fee_recipient
  have hlbS : serialize (.byteVector 256) (.bytes (bytes x.logs_bloom.val)) =
      .ok (bytes x.logs_bloom.val) := by
    have : (bytes x.logs_bloom.val).size = 256 := by rw [bytes_size]; exact hlb
    simp [serialize, this, bytesPerOffset]
    rfl
  have hedS : serialize (.byteList 32) (.bytes (bytes x.extra_data.val)) =
      .ok (bytes x.extra_data.val) := by
    exact byteList_ser _ _ (by rw [bytes_size]; exact hed)
      (by rw [bytes_size]; simp only [alloc.vec.Vec.length] at hed; omega)
  have hbfS : serialize Desc.uint256 (.uint (leValue UScalar.val x.base_fee_per_gas.val)) =
      .ok (bytes x.base_fee_per_gas.val) := by
    have hl : x.base_fee_per_gas.val.length = 32 := by simp
    have hlt := leValue_lt x.base_fee_per_gas.val
    rw [hl] at hlt
    have hfit : uintFits 32 (leValue UScalar.val x.base_fee_per_gas.val) = true := by
      simp only [uintFits, beq_iff_eq, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (by simpa using hlt)
    simp only [serialize, Desc.uint256, hfit, ↓reduceIte]
    have he := uintBytes_leValue x.base_fee_per_gas.val
    rw [hl] at he
    rw [he]
  have htxS : serialize (.list (.byteList 1073741824) 1048576)
      (.seq (x.transactions.val.map fun t => .bytes (bytes t.val))) =
      .ok (varLayout (x.transactions.val.map fun t => bytes t.val)) := by
    rw [serialize_list_var _ rfl _ _ _ (serializeEach_of _ (fun t => .bytes (bytes t.val))
      (fun t : libssz_types.list.SszList Std.U8 1073741824#usize => bytes t.val) _ (fun t ht => by
        exact byteList_ser _ _ (by rw [bytes_size]; exact htxs t ht)
          (by rw [bytes_size]; have := htxs t ht; simp only [alloc.vec.Vec.length] at this; omega)))
      (by simpa using htx)]
    have : ¬ ((varLayout (x.transactions.val.map fun t => bytes t.val)).size ≥ 2 ^ 32) := by
      omega
    simp only [this, ↓reduceIte]
  have hwdS : serialize (.list (.container wdNames wdFields) 16)
      (.seq (x.withdrawals.val.map wdV)) = .ok (concatParts (x.withdrawals.val.map wdEnc)) := by
    refine serialize_list_fixed _ rfl 16 _ _
      (serializeEach_of _ wdV wdEnc _ (fun w _ => Withdrawal.ethlib_encode w)) 44
      (by simp only [List.mem_map]; rintro _ ⟨w, _, rfl⟩; exact wdEnc_size w)
      (by simpa using hwd) ?_
    simp only [List.length_map]
    simp only [alloc.vec.Vec.length] at hwd
    omega
  rw [epV, serialize]
  simp only [serializeStruct, epFields]
  rw [serializeFields_cons, hb32, ex_ok_bind, serializeFields_cons, hb20, ex_ok_bind,
    serializeFields_cons, hb32, ex_ok_bind, serializeFields_cons, hb32, ex_ok_bind,
    serializeFields_cons, hlbS, ex_ok_bind, serializeFields_cons, hb32, ex_ok_bind,
    serializeFields_cons, U64.ser, ex_ok_bind, serializeFields_cons, U64.ser, ex_ok_bind,
    serializeFields_cons, U64.ser, ex_ok_bind, serializeFields_cons, U64.ser, ex_ok_bind,
    serializeFields_cons, hedS, ex_ok_bind, serializeFields_cons, hbfS, ex_ok_bind,
    serializeFields_cons, hb32, ex_ok_bind, serializeFields_cons, htxS, ex_ok_bind,
    serializeFields_cons, hwdS, ex_ok_bind, serializeFields_nil]
  simp only [pure, Except.pure, ex_ok_bind]
  have hf : [Desc.byteVector 32, Desc.byteVector 20, Desc.byteVector 32, Desc.byteVector 32,
      Desc.byteVector 256, Desc.byteVector 32, Desc.uint64, Desc.uint64, Desc.uint64, Desc.uint64,
      Desc.byteList 32, Desc.uint256, Desc.byteVector 32, (Desc.byteList 1073741824).list 1048576,
      (Desc.container wdNames wdFields).list 16].map Desc.isFixed =
      [true, true, true, true, true, true, true, true, true, true, false, true, true, false,
        false] := by decide
  have hlb' : x.logs_bloom.val.length = 256 := hlb
  rw [hf, assemble]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, headWidth, headWidthFrom, bodyWidth,
    bodyWidthFrom, headOf, headOfFrom, bodiesOf, bodiesOfFrom, ↓reduceIte, bytesPerOffset,
    Bool.false_eq_true, bytes_size, uintBytes_size, hlb']
  split
  · rename_i hc
    exfalso
    simp [wdEnc_concat_size] at hc
    simp only [alloc.vec.Vec.length] at hsize
    omega
  · simp [epEnc, pure, Except.pure]

/-- **`ExecutionPayload` encode ≡ EthLib** (total under 2³²). -/
theorem ExecutionPayload.encode.agrees (x : libssz_types.verif_example.ExecutionPayload)
    (hlb : x.logs_bloom.length = 256) (hed : x.extra_data.length ≤ 32)
    (htx : x.transactions.length ≤ 1048576)
    (htxs : ∀ t ∈ x.transactions.val, t.length ≤ 1073741824)
    (hwd : x.withdrawals.length ≤ 16) (buf : alloc.vec.Vec Std.U8)
    (hsz : (epEnc x).size < 2 ^ 32) (h : buf.length + (epEnc x).size ≤ Usize.max) :
    libssz_types.verif_example.ExecutionPayload.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container epNames epFields) (epV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  apply WP.spec_mono (ExecutionPayload.ssz_append.bytes_spec x hlb buf h)
  intro buf' hb'
  exact ⟨_, ExecutionPayload.ethlib_encode x hlb hed htx htxs hwd hsz, hb'⟩

end Libssz.SszTypes
