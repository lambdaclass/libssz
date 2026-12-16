module
public import Libssz.SszTypes.Proofs.Payload
public import Libssz.SszTypes.Proofs.Codec
public import Libssz.Proofs.FixedContainers
public import EthLib.Consensus.Containers.Execution

@[expose] public section

/-!
# The encode and decode of `ExecutionPayload` (capella)

`ExecutionPayload` derives `SszEncode`: `ssz_append` writes the fixed part with
`ContainerEncoder` and then the bodies of its three lists.

* `extra_data`, an `SszList<u8, 32>`;
* `transactions`, a list of byte lists, through the theorem on lists of variable-size items
  (`Libssz/Proofs/VarEncode.lean`);
* `withdrawals`, a list of `Withdrawal`, through the `ssz_append_fixed_slice` that the macro
  writes for `Withdrawal`.

The theorem on lists of fixed-size items holds for any item, and a list of withdrawals is one.

`ExecutionPayload` and `Withdrawal` also derive `SszDecode`: for every input under 4 GiB,
`from_ssz_bytes` accepts what EthLib accepts, with the same value, and rejects the rest with a
matching error (`ErrMatch`).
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
  rw [serialize_list_seq]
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
    simp [wdEnc, concatParts, ByteArray.append_assoc]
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
  simp only [ByteArray.append_assoc]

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
    have := congrArg ByteArray.size hW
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
      simp only [List.getElem_drop, List.map_cons, List.map_nil, concatParts, ByteArray.append_empty]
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
      have := congrArg ByteArray.size hb2
      rw [bytes_size, ByteArray.size_append, bytes_size, wdEnc_concat_size] at this
      simp only [alloc.vec.Vec.length, this, List.length_take, List.length_drop]
      simp only [Slice.length] at hm1
      omega
    apply WP.spec_mono (wd_outer.spec items b2 per i5 hper (by scalar_tac) (by
      rw [hb2l]; simp only [Slice.length] at hm1 hb ⊢; scalar_tac))
    intro b' h
    rw [h, hb2, ByteArray.append_assoc, ← concatParts_append, ← List.map_append, hi5,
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
  simp only [epEnc, ByteArray.size_append, bytes_size, uintBytes_size, wdEnc_concat_size] at hb ⊢
  simp only [alloc.vec.Vec.length] at hlb ⊢
  simp [hlb]

/-! ### The fields of `ExecutionPayload` -/

private theorem U8.wr (x : Std.U8) (out : Slice Std.U8) (h : out.length = 1) :
    libssz_codec.U8.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out ⦃ out' =>
      bytes out'.val = ⟨#[byte x]⟩ ⦄ := by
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
      have := congrArg (fun b : Bytes => b.data.toList) hencv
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
    rw [hd, List.map_cons, concatParts, ByteArray.size_append, bytes_size] at h
    step as ⟨ t, ht ⟩
    step with SszListU8.encoded_len t as ⟨ n, hn ⟩
    step as ⟨ d1, hd1 ⟩
    step as ⟨ i3, hi3 ⟩
    apply WP.spec_mono (txs_len_loop v d1 i3 (by scalar_tac) (by
      rw [hd1, hn, hi3, ht]; simp only [alloc.vec.Vec.length]; omega))
    intro r hr
    rw [hr, hd, List.map_cons, concatParts, ByteArray.size_append, bytes_size, hd1, hn, hi3, ht]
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
theorem ArrayU8N.append_fixed (N : Std.Usize) (hN : N.val < 2 ^ 32)
    (ce : libssz_codec.encode.ContainerEncoder) (a : Std.Array Std.U8 N) (L0 : List UInt8) (F : Nat)
    (head body : List UInt8) (hinv : EncInv ce L0 F head body)
    (hfit : head.length + (bytes a.val).size ≤ F) :
    libssz_codec.encode.ContainerEncoder.append_fixed
      (libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode N) ce a ⦃ ce' back =>
      EncInv ce' L0 F (head ++ (bytes a.val).data.toList) body ∧ ∀ c, (back c).buf = c.buf ⦄ :=
  append_fixed.spec_write _ (fun a : Std.Array Std.U8 N => bytes a.val) N rfl rfl ce a L0 F head
    body (by simp) (fun out ho => ArrayU8N.wr N hN a out ho) hinv hfit

/-- A field `u64` of the fixed part, written in place. -/
theorem U64.append_fixed (ce : libssz_codec.encode.ContainerEncoder) (a : Std.U64)
    (L0 : List UInt8) (F : Nat) (head body : List UInt8) (hinv : EncInv ce L0 F head body)
    (hfit : head.length + (uintBytes 8 a.val).size ≤ F) :
    libssz_codec.encode.ContainerEncoder.append_fixed libssz_types.U64.Insts.LibsszEncodeSszEncode
      ce a ⦃ ce' back =>
      EncInv ce' L0 F (head ++ (uintBytes 8 a.val).data.toList) body ∧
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
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [bytes, ByteArray.toList_data_append, hce, epEnc, List.toList_toArray]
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
  rw [epV, serialize_container_seq]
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
  rw [assembleStruct, hf, assemble_eq]
  simp only [List.zip_cons_cons, List.zip_nil_right, headWidth, headWidthFrom, bodyWidth,
    bodyWidthFrom, headOf, headOfFrom, bodiesOf, bodiesOfFrom, ↓reduceIte, bytesPerOffset,
    Bool.false_eq_true, bytes_size, uintBytes_size, hlb']
  split
  · rename_i hc
    exfalso
    simp [wdEnc_concat_size] at hc
    simp only [alloc.vec.Vec.length] at hsize
    omega
  · simp [epEnc, pure, Except.pure, ByteArray.append_assoc]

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

/-! ## Decode -/

private theorem Withdrawal.dec_is_fixed_size :
    libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode.is_fixed_size = ok true := by
  simp [libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.is_fixed_size]

private theorem Withdrawal.dec_fixed_size :
    libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode.fixed_size =
      ok 44#usize := by
  simp only [libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode.fixed_size,
    Withdrawal.dec_is_fixed_size, libssz_types.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_types.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

/-- **`Withdrawal` decode ≡ EthLib.** For every input shorter than 2³² bytes,
`Withdrawal::from_ssz_bytes` and EthLib accept the same inputs, with the same value, and reject
the same ones, with corresponding errors (`ErrMatch`). -/
theorem Withdrawal.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees wdV r (deserialize (.container wdNames wdFields) (bytes s.val)) ⦄ := by
  rw [eth_decode_fixed wdNames wdFields [8, 8, 20, 8] rfl _ (by rw [bytes_size]; exact hs)]
  simp only [bytes_size, cuts, wdFields, List.sum_cons, List.sum_nil, Nat.reduceAdd]
  unfold libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  simp only [Withdrawal.dec_is_fixed_size, Withdrawal.dec_fixed_size, bind_ok, ↓reduceIte]
  have hl := Slice.len_val s
  by_cases hne : s.length ≠ 44
  · have : (s.len != 44#usize) = true := by simp; scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, hne, ne_eq, not_false_eq_true, Agrees]
    have := ErrMatch.fixedLength 44#usize s.len
    rw [hl] at this
    exact this
  have hl' : s.val.length = 44 := by simp [Slice.length] at hne; exact hne
  have : ¬ (s.len != 44#usize) = true := by simp; scalar_tac
  simp only [this, Bool.false_eq_true, ↓reduceIte, hl', ne_eq, not_true_eq_false,
    libssz_types.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_types.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok]
  rw [deserializeFields, deserializeFields, deserializeFields, deserializeFields,
    deserializeFields]
  fixed_field s1 r1 hr1 := s, 8#usize from (List.drop_zero (l := s.val)).symm using U64.dec
  fixed_field s2 r2 hr2 := r1, 8#usize from hr1 using U64.dec
  fixed_field s3 r3 hr3 := r2, 20#usize from hr2 using ArrayU8N.from_ssz_bytes.spec 20#usize
  fixed_field s4 r4 hr4 := r3, 8#usize from hr3 using U64.dec
  simp only [WP.spec_ok, Except.pure, ex_ok_bind, Agrees]
  rfl

/-! ### Bridges for the fields of `ExecutionPayload` -/

/-- A decode that agrees with EthLib, on an input that EthLib accepts, succeeds. -/
theorem _root_.Libssz.Proofs.Agrees.ok_of {α : Type} {toV : α → Value}
    {r : core.result.Result α libssz_codec.error.DecodeError} {D : Except Err Value}
    (h : Agrees toV r D) (hD : ∃ x, D = .ok x) : ∃ v, r = .Ok v ∧ D = .ok (toV v) := by
  obtain ⟨x, rfl⟩ := hD
  cases r with
  | Ok v => exact ⟨v, rfl, by rw [Agrees.ok_eq h]⟩
  | Err e => simp [Agrees] at h

private theorem map_uint_inj {l₁ l₂ : List Std.U8}
    (h : l₁.map (fun x => Value.uint x.val) = l₂.map (fun x => Value.uint x.val)) :
    l₁ = l₂ := by
  have hinj : Function.Injective (fun x : Std.U8 => Value.uint x.val) := by
    intro a b hab
    simp only [Value.uint.injEq] at hab
    exact UScalar.eq_of_val_eq hab
  exact (List.map_injective_iff.mpr hinj) h

/-- EthLib on a list of bytes, in closed form. -/
private theorem deserialize_list_u8 (N : Nat) (l : List Std.U8) (hs : l.length < 2 ^ 32) :
    deserialize (.list Desc.uint8 N) (bytes l) =
      if l.length > N then .error (.overLimit N l.length)
      else .ok (.seq (l.map fun x => .uint x.val)) := by
  rw [show Desc.uint8 = .uint 1 from rfl, deserialize_list_uint 1 N l (by decide) hs]
  by_cases h0 : l.length = 0
  · have : l = [] := List.length_eq_zero_iff.mp h0
    subst this
    simp
  simp only [h0, ↓reduceIte, Nat.mod_one, ne_eq, not_true_eq_false, Nat.div_one]
  split
  · rfl
  · rw [show l.map (fun x => Value.uint x.val) = (l.map (·.val)).map Value.uint by
      simp [List.map_map], map_val_eq_chunkVal_one l, List.map_map]
    rfl

/-- EthLib on a `ByteList[N]`, in closed form. -/
private theorem deserialize_byteList (N : Nat) (l : List Std.U8) (hs : l.length < 2 ^ 32) :
    deserialize (.byteList N) (bytes l) =
      if l.length > N then .error (.overLimit N l.length) else .ok (.bytes (bytes l)) := by
  have h32 : ¬ (l.length ≥ 2 ^ (8 * bytesPerOffset)) := by rw [bytesPerOffset]; omega
  simp only [deserialize, bytes_size, h32, ↓reduceIte]
  split <;> rfl

/-- `SszList<u8, N>::from_ssz_bytes` against EthLib's `ByteList[N]`. -/
private theorem SszListU8.byteList_spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.U8.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList Std.U8 N => .bytes (bytes l.val)) r
        (deserialize (.byteList N.val) (bytes s.val)) ⦄ := by
  apply WP.spec_mono (SszListU8.from_ssz_bytes.spec N s hs)
  intro r hr
  rw [deserialize_list_u8 _ _ hs] at hr
  rw [deserialize_byteList _ _ hs]
  split at hr
  · rename_i hgt
    simp only [hgt, ↓reduceIte]
    cases r with
    | Ok v => exact hr.elim
    | Err e => exact hr
  · rename_i hle
    simp only [hle, ↓reduceIte]
    cases r with
    | Ok v =>
      simp only [Agrees, Value.seq.injEq] at hr ⊢
      rw [map_uint_inj hr]
    | Err e => exact hr.elim

/-- EthLib on a vector of `n` bytes, given `n` bytes. -/
private theorem deserialize_vector_u8 (n : Nat) (l : List Std.U8) (hl : l.length = n)
    (hn : 0 < n) (hs : n < 2 ^ 32) :
    deserialize (.vector Desc.uint8 n) (bytes l) = .ok (.seq (l.map fun x => .uint x.val)) := by
  have hdes : deserialize (.vector Desc.uint8 n) (bytes l) =
      deserialize (.list Desc.uint8 n) (bytes l) := by
    rw [deserialize, deserialize]
    have h32' : ¬ (1 * n ≥ 2 ^ (8 * bytesPerOffset)) := by simp [bytesPerOffset]; omega
    have hne0 : (1 * n == 0) = false := by simp; omega
    have hb : (bytes l).size = 1 * n := by rw [bytes_size]; omega
    simp only [vectorSlices, listSlices, show Desc.fixedSize Desc.uint8 = some 1 from rfl, hb,
      h32', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne0,
      show (1 == 0) = false from rfl, Nat.mul_mod_right, Nat.mul_div_cancel_left _ Nat.one_pos,
      lt_irrefl]
  rw [hdes, deserialize_list_u8 n l (by omega)]
  simp [hl]

/-- `SszVector<u8, 256>::from_ssz_bytes` on 256 bytes: it succeeds, with EthLib's
`ByteVector[256]`. -/
private theorem SszVectorU8.bytes_ok (s : Slice Std.U8) (hl : s.length = 256) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes 256#usize
      libssz_codec.U8.Insts.LibsszDecodeSszDecode s ⦃ r => ∃ v, r = .Ok v ∧
        deserialize (.byteVector 256) (bytes s.val) =
          .ok ((fun v : libssz_types.vector.SszVector Std.U8 256#usize =>
            .bytes (bytes v.val)) v) ⦄ := by
  apply WP.spec_mono (SszVectorU8.from_ssz_bytes.spec 256#usize (by decide) s (by omega))
  intro r hr
  have hv := deserialize_vector_u8 (256#usize).val s.val hl (by decide) (by decide)
  obtain ⟨v, rfl, hv'⟩ := Agrees.ok_of hr ⟨_, hv⟩
  refine ⟨v, rfl, ?_⟩
  rw [hv] at hv'
  simp only [Except.ok.injEq, Value.seq.injEq] at hv'
  have hb : (bytes s.val).size = 256 := by rw [bytes_size]; exact hl
  simp only [deserialize, hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bytesPerOffset]
  rw [map_uint_inj hv']
  rfl

/-- `u64` on 8 bytes: it succeeds, with EthLib's value. -/
theorem U64.dec_ok (s : Slice Std.U8) (h : s.length = 8) :
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r => ∃ v, r = .Ok v ∧
      deserialize Desc.uint64 (bytes s.val) = .ok ((fun x : Std.U64 => .uint x.val) v) ⦄ := by
  apply WP.spec_mono (U64.from_ssz_bytes.spec s)
  intro r hr
  refine Agrees.ok_of hr ⟨.uint (readUint (bytes s.val) 0 8), ?_⟩
  have : (bytes s.val).size = 8 := by rw [bytes_size]; exact h
  rw [deserialize.eq_def]; simp only [Desc.uint64, this, bne_self_eq_false]; rfl

/-- `[u8; N]` on `N` bytes: it succeeds, with EthLib's value. -/
theorem ArrayU8N.dec_ok (N : Std.Usize) (hN : N.val < 2 ^ 32) (s : Slice Std.U8)
    (h : s.length = N.val) :
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.from_ssz_bytes N s ⦃ r =>
      ∃ v, r = .Ok v ∧
      deserialize (.byteVector N.val) (bytes s.val) =
        .ok ((fun a : Std.Array Std.U8 N => .bytes (bytes a.val)) v) ⦄ := by
  apply WP.spec_mono (ArrayU8N.from_ssz_bytes.spec N s (by omega))
  intro r hr
  refine Agrees.ok_of hr ⟨.bytes (bytes s.val), ?_⟩
  have h1 : (bytes s.val).size = N.val := by rw [bytes_size]; exact h
  have hlt : ¬ (2 ^ (8 * bytesPerOffset) ≤ N.val) := by rw [bytesPerOffset]; omega
  simp only [deserialize, h1, hlt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- EthLib on a list of fixed-size items, in closed form, up to the decode of each item. -/
private theorem deserialize_list_fixed (d : Desc) (w cap : Nat) (hd : d.fixedSize = some w)
    (hw : 0 < w) (l : List Std.U8) (hs : l.length < 2 ^ 32) :
    deserialize (.list d cap) (bytes l) =
      if l.length = 0 then .ok (.seq [])
      else if l.length % w ≠ 0 then .error (.scopeUndivided l.length w)
      else if l.length / w > cap then .error (.overLimit cap (l.length / w))
      else Value.seq <$> deserializeEach d
        ((List.range (l.length / w)).map fun k => bytes ((l.drop (k * w)).take w)) := by
  rw [deserialize]
  simp only [listSlices, bytes_size, hd, bytesPerOffset]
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

/-- EthLib on items that each decode to the value of a Rust item. -/
private theorem deserializeEach_forall₂ {α : Type} (d : Desc) (f : α → Value) :
    ∀ (cs : List Bytes) (ws : List α),
      List.Forall₂ (fun c w => deserialize d c = .ok (f w)) cs ws →
      deserializeEach d cs = .ok (ws.map f)
  | [], [], _ => deserializeEach_nil d
  | c :: cs, w :: ws, h => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.mp h
    rw [deserializeEach_cons, h1, ex_ok_bind, deserializeEach_forall₂ d f cs ws h2]
    rfl

/-- EthLib on a 44-byte withdrawal whose four fields decode to `v1`, `v2`, `v3`, `v4`. -/
private theorem wd_chunk (c : List Std.U8) (hc : c.length = 44) (v1 v2 : Std.U64)
    (v3 : Std.Array Std.U8 20#usize) (v4 : Std.U64)
    (h1 : deserialize Desc.uint64 (bytes (c.take 8)) = .ok (.uint v1.val))
    (h2 : deserialize Desc.uint64 (bytes ((c.drop 8).take 8)) = .ok (.uint v2.val))
    (h3 : deserialize (.byteVector 20) (bytes ((c.drop 16).take 20)) =
      .ok (.bytes (bytes v3.val)))
    (h4 : deserialize Desc.uint64 (bytes ((c.drop 36).take 8)) = .ok (.uint v4.val)) :
    deserialize (.container wdNames wdFields) (bytes c) =
      .ok (wdV { index := v1, validator_index := v2, address := v3, amount := v4 }) := by
  rw [eth_decode_fixed wdNames wdFields [8, 8, 20, 8] rfl _ (by rw [bytes_size]; omega)]
  simp only [bytes_size, hc, cuts, wdFields, List.sum_cons, List.sum_nil, Nat.reduceAdd,
    ne_eq, not_true_eq_false, ↓reduceIte]
  simp only [bytes_extract, Nat.reduceSub, List.drop_zero]
  rw [deserializeFields, deserializeFields, deserializeFields, deserializeFields,
    deserializeFields, h1, h2, h3, h4]
  rfl

/-- The loop of `Withdrawal::ssz_decode_fixed_vec`: from chunk `i` on, each 44-byte chunk
decodes, to the value EthLib gives for it. -/
private theorem wd_loop0.spec (s : Slice Std.U8) (count : Std.Usize)
    (result : alloc.vec.Vec libssz_types.verif_example.Withdrawal) (i : Std.Usize)
    (hc : count.val * 44 = s.length) (hi : i.val ≤ count.val) (hrl : result.length = i.val) :
    libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec_loop0
      s 44#usize count result i ⦃ r => ∃ v, r = .Ok v ∧ ∃ ws, v.val = result.val ++ ws ∧
        List.Forall₂ (fun c w => deserialize (.container wdNames wdFields) c = .ok (wdV w))
          ((List.range' i.val (count.val - i.val)).map
            fun k => bytes ((s.val.drop (k * 44)).take 44)) ws ⦄ := by
  unfold libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec_loop0
  spec_split
  · have hlt : i.val < count.val := by scalar_tac
    step as ⟨ a, ha ⟩
    step as ⟨ i1, hi1 ⟩
    step as ⟨ b, hb ⟩
    step as ⟨ rem, hrem, hreml ⟩
    have hremv : rem.val = (s.val.drop (i.val * 44)).take 44 := by
      rw [hrem, List.slice, ha, hb, hi1]
      congr 1
      simp only [Nat.add_mul, Nat.one_mul]; omega
    have hrl44 : rem.val.length = 44 := by
      rw [hremv, List.length_take, List.length_drop]
      have : (i.val + 1) * 44 ≤ s.length := by rw [← hc]; nlinarith
      simp only [Slice.length] at this
      rw [Nat.add_mul] at this
      omega
    simp only [libssz_types.U64.Insts.LibsszDecodeSszDecode.fixed_size,
      libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
      libssz_types.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size,
      libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok]
    step with core.slice.Slice.split_at.spec rem 8#usize (by simp [Slice.length, hrl44])
      as ⟨ s1, r1, _, _, hs1, hr1 ⟩
    step with U64.dec_ok s1 (by simp [Slice.length, hs1, hrl44]) as ⟨ x1, v1, hx1e, hv1 ⟩
    simp only [hx1e, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with core.slice.Slice.split_at.spec r1 8#usize
      (by simp [Slice.length, hr1, hrl44]) as ⟨ s2, r2, _, _, hs2, hr2 ⟩
    step with U64.dec_ok s2 (by simp [Slice.length, hs2, hr1, hrl44]) as ⟨ x2, v2, hx2e, hv2 ⟩
    simp only [hx2e, bind_ok]
    step with core.slice.Slice.split_at.spec r2 20#usize
      (by simp [Slice.length, hr2, hr1, hrl44]) as ⟨ s3, r3, _, _, hs3, hr3 ⟩
    step with ArrayU8N.dec_ok 20#usize (by decide) s3
      (by simp [Slice.length, hs3, hr2, hr1, hrl44]) as ⟨ x3, v3, hx3e, hv3 ⟩
    simp only [hx3e, bind_ok]
    step with core.slice.Slice.split_at.spec r3 8#usize
      (by simp [Slice.length, hr3, hr2, hr1, hrl44]) as ⟨ s4, r4, _, _, hs4, hr4 ⟩
    step with U64.dec_ok s4 (by simp [Slice.length, hs4, hr3, hr2, hr1, hrl44])
      as ⟨ x4, v4, hx4e, hv4 ⟩
    simp only [hx4e, bind_ok]
    step as ⟨ result1, hres1 ⟩
    have hch := wd_chunk rem.val hrl44 v1 v2 v3 v4 (by rw [← hs1]; exact hv1)
      (by rw [← hr1, ← hs2]; exact hv2)
      (by rw [show 16 = 8 + 8 from rfl, ← List.drop_drop, ← hr1, ← hr2, ← hs3]; exact hv3)
      (by rw [show 36 = 8 + 8 + 20 from rfl, ← List.drop_drop, ← List.drop_drop, ← hr1,
        ← hr2, ← hr3, ← hs4]; exact hv4)
    apply WP.spec_mono (wd_loop0.spec s count result1 i1 hc (by scalar_tac)
      (by simp [hres1, hrl]; scalar_tac))
    rintro r ⟨v, rfl, ws, hv, hf⟩
    refine ⟨v, rfl, { index := v1, validator_index := v2, address := v3, amount := v4 } :: ws,
      by simp [hv, hres1], ?_⟩
    rw [show count.val - i.val = (count.val - (i.val + 1)) + 1 by omega, List.range'_succ,
      List.map_cons]
    rw [hi1] at hf
    rw [hremv] at hch
    exact List.Forall₂.cons hch hf
  · simp only [WP.spec_ok]
    have : i.val = count.val := by scalar_tac
    refine ⟨result, rfl, [], by simp, ?_⟩
    rw [this, Nat.sub_self, List.range'_zero, List.map_nil]
    exact List.Forall₂.nil
termination_by count.val - i.val
decreasing_by scalar_decr_tac

/-- `Withdrawal::ssz_decode_fixed_vec` on a whole number of withdrawals: each 44-byte chunk
decodes, to the value EthLib gives. -/
private theorem Withdrawal.ssz_decode_fixed_vec.spec (s : Slice Std.U8)
    (hm : s.length % 44 = 0) :
    libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec s
      ⦃ r => ∃ v, r = .Ok v ∧
        List.Forall₂ (fun c w => deserialize (.container wdNames wdFields) c = .ok (wdV w))
          ((List.range (s.length / 44)).map fun k => bytes ((s.val.drop (k * 44)).take 44))
          v.val ⦄ := by
  unfold libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode.ssz_decode_fixed_vec
  simp only [Withdrawal.dec_is_fixed_size, Withdrawal.dec_fixed_size, bind_ok, ↓reduceIte,
    show (44#usize > 0#usize) by decide]
  have hlen := Slice.len_val s
  step as ⟨ i1, hi1 ⟩
  have hi1' : ¬ (i1 != 0#usize) = true := by
    simp only [bne_iff_ne, ne_eq, not_not]
    apply UScalar.eq_of_val_eq
    rw [hi1, hlen]; simpa using hm
  simp only [hi1', Bool.false_eq_true, ↓reduceIte]
  step as ⟨ count, hcount ⟩
  simp only [massert, show (44#usize != 0#usize) = true by decide, ↓reduceIte, bind_ok]
  have hcv : count.val * 44 = s.length := by
    rw [hcount, hlen]
    omega
  apply WP.spec_mono (wd_loop0.spec s count _ 0#usize hcv (by simp)
    (by simp [alloc.vec.Vec.with_capacity]))
  rintro r ⟨v, rfl, ws, hv, hf⟩
  refine ⟨v, rfl, ?_⟩
  have hc' : count.val = s.length / 44 := by omega
  rw [hv]
  simpa [alloc.vec.Vec.with_capacity, ← List.range_eq_range', hc'] using hf

/-- **Decode of `Vec<Withdrawal>`** (and so of `SszList<Withdrawal, N>`). -/
private theorem Withdrawal.decode_list.spec (s : Slice Std.U8) (max : Std.Usize)
    (hs : s.length < 2 ^ 32) :
    libssz_codec.decode.decode_list_with_max
      libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_types.verif_example.Withdrawal =>
          .seq (v.val.map wdV)) r
        (deserialize (.list (.container wdNames wdFields) max.val) (bytes s.val)) ⦄ := by
  unfold libssz_codec.decode.decode_list_with_max
  simp only [libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode,
    Withdrawal.dec_is_fixed_size, Withdrawal.dec_fixed_size, step_simps]
  have hlen := Slice.len_val s
  rw [deserialize_list_fixed _ 44 max.val rfl (by decide) s.val (by simpa using hs)]
  step as ⟨ b, hb ⟩
  by_cases h0 : s.length = 0
  · have hb' : b = true := by simpa [h0] using hb
    have h0' : (↑s : List Std.U8).length = 0 := h0
    simp only [hb', ↓reduceIte, WP.spec_ok, h0', Agrees]
    rfl
  have hb' : b = false := by simpa [h0] using hb
  have h0' : (↑s : List Std.U8).length ≠ 0 := h0
  simp only [hb', Bool.false_eq_true, ↓reduceIte, h0', show ¬ (44#usize = 0#usize) by decide,
    core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok]
  by_cases hm : s.length % 44 = 0
  · have hm' : (s.len.val % (44#usize).val == 0) = true := by simp [hlen, hm]
    have hm'' : ¬ ((↑s : List Std.U8).length % 44 ≠ 0) := by simpa using hm
    simp only [hm', hm'', ↓reduceIte]
    step as ⟨ len, hl ⟩
    have hlv : len.val = (↑s : List Std.U8).length / 44 := by rw [hl, hlen]
    split
    · rename_i hgt
      have hgt' : (↑s : List Std.U8).length / 44 > max.val := by rw [← hlv]; scalar_tac
      simp only [WP.spec_ok, hgt', ↓reduceIte, Agrees]
      rw [← hlv]
      exact ErrMatch.overLimit max len
    · rename_i hle
      have hle' : ¬ ((↑s : List Std.U8).length / 44 > max.val) := by rw [← hlv]; scalar_tac
      simp only [hle', ↓reduceIte]
      apply WP.spec_mono (Withdrawal.ssz_decode_fixed_vec.spec s hm)
      rintro r ⟨v, rfl, hf⟩
      rw [deserializeEach_forall₂ _ wdV _ _ hf]
      rfl
  · have hm' : (s.len.val % (44#usize).val == 0) = false := by simp [hlen, hm]
    have hm'' : (↑s : List Std.U8).length % 44 ≠ 0 := hm
    simp only [hm', Bool.false_eq_true, ↓reduceIte, WP.spec_ok, ne_eq, hm'',
      not_false_eq_true]
    simp only [Agrees]
    have := ErrMatch.undivided 44#usize s.len
    rw [hlen] at this
    exact this

/-- A computation equal to `ok v` returns `v`: a step that evaluates a bind without `simp`. -/
theorem _root_.Libssz.Proofs.spec_of_eq {α : Type} {m : Result α} {v : α} (h : m = ok v) :
    m ⦃ r => r = v ⦄ := by
  rw [h, WP.spec_ok]

/-- `x + y` succeeds with `z` when the sum is `z`. -/
theorem _root_.Libssz.Proofs.add_eq_ok (x y z : Std.Usize) (h : x.val + y.val = z.val) : x + y = ok z := by
  apply ok_of_spec
  apply WP.spec_mono (UScalar.add_spec (x := x) (y := y) (by have := z.hBounds; scalar_tac))
  intro r hr
  exact UScalar.eq_of_val_eq (by omega)

/-! ### `ContainerDecoder` on fields that cannot fail -/

/-- `decode_fixed` on a field whose decode of `w` bytes always succeeds, with a value that
satisfies `P`. -/
private theorem decode_fixed_ok {T : Type} (inst : libssz_codec.decode.SszDecode T) (dsc : Desc)
    (toV : T → Value) (P : T → Prop) (w : Std.Usize) (hw : inst.fixed_size = ok w)
    (hdec : ∀ s' : Slice Std.U8, s'.length = w.val → inst.from_ssz_bytes s' ⦃ r =>
      ∃ v, r = .Ok v ∧ deserialize dsc (bytes s'.val) = .ok (toV v) ∧ P v ⦄)
    (dc : libssz_codec.decode.ContainerDecoder) (s : Slice Std.U8) (F cur : Nat)
    (offs : List Nat) (vi : Nat) (hinv : DecInv dc s F cur offs vi)
    (hfit : cur + w.val ≤ s.length) :
    libssz_codec.decode.ContainerDecoder.decode_fixed inst dc ⦃ r dc' => ∃ v, r = .Ok v ∧
      deserialize dsc ((bytes s.val).extract cur (cur + w.val)) = .ok (toV v) ∧ P v ∧
      DecInv dc' s F (cur + w.val) offs vi ⦄ := by
  obtain ⟨hb, hF, hc, ho, hn, hv⟩ := hinv
  subst hb
  unfold libssz_codec.decode.ContainerDecoder.decode_fixed
  simp only [hw, bind_ok]
  have hl := Slice.len_val dc.bytes
  step as ⟨ e, he ⟩
  simp only [show ¬ (e > dc.bytes.len) by scalar_tac, ↓reduceIte]
  step as ⟨ s1, hs1 ⟩
  have hs1l : s1.length = w.val := by
    simp only [Slice.length, hs1, List.slice, List.length_take, List.length_drop]
    simp only [Slice.length] at hfit
    omega
  step with hdec s1 hs1l as ⟨ r, v, hr, hv', hp ⟩
  have hext : bytes s1.val = (bytes dc.bytes.val).extract cur (cur + w.val) := by
    rw [hs1, bytes_slice, he, hc]
  rw [hext] at hv'
  simp only [hr, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
  exact ⟨v, rfl, hv', hp, rfl, hF, by rw [he, hc], ho, hn, hv⟩

/-- `decode_fixed_part` on a fixed-size field whose decode of `w` bytes always succeeds, with a
value that satisfies `P`: the decoded field satisfies `P` too. -/
theorem fixed_part_ok_with {T : Type} (inst : libssz_codec.decode.SszDecode T) (dsc : Desc)
    (toV : T → Value) (P : T → Prop) (w : Std.Usize) (hfix : inst.is_fixed_size = ok true)
    (hw : inst.fixed_size = ok w)
    (hdec : ∀ s' : Slice Std.U8, s'.length = w.val → inst.from_ssz_bytes s' ⦃ r =>
      ∃ v, r = .Ok v ∧ deserialize dsc (bytes s'.val) = .ok (toV v) ∧ P v ⦄)
    (dc : libssz_codec.decode.ContainerDecoder) (s : Slice Std.U8) (F cur : Nat)
    (offs : List Nat) (vi : Nat) (hinv : DecInv dc s F cur offs vi)
    (hfit : cur + w.val ≤ s.length) :
    libssz_codec.decode.ContainerDecoder.decode_fixed_part inst dc ⦃ r dc' => ∃ v,
      r = .Ok (some v) ∧
      deserialize dsc ((bytes s.val).extract cur (cur + w.val)) = .ok (toV v) ∧ P v ∧
      DecInv dc' s F (cur + w.val) offs vi ⦄ := by
  unfold libssz_codec.decode.ContainerDecoder.decode_fixed_part
  simp only [hfix, bind_ok, ↓reduceIte]
  step with decode_fixed_ok inst dsc toV P w hw hdec dc s F cur offs vi hinv hfit
    as ⟨ r, dc1, v, hr, hv, hp, hinv1 ⟩
  simp only [hr, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
  exact ⟨v, rfl, hv, hp, hinv1⟩

/-- `decode_fixed_part` on a fixed-size field whose decode of `w` bytes always succeeds. -/
theorem fixed_part_ok {T : Type} (inst : libssz_codec.decode.SszDecode T) (dsc : Desc)
    (toV : T → Value) (w : Std.Usize) (hfix : inst.is_fixed_size = ok true)
    (hw : inst.fixed_size = ok w)
    (hdec : ∀ s' : Slice Std.U8, s'.length = w.val → inst.from_ssz_bytes s' ⦃ r =>
      ∃ v, r = .Ok v ∧ deserialize dsc (bytes s'.val) = .ok (toV v) ⦄)
    (dc : libssz_codec.decode.ContainerDecoder) (s : Slice Std.U8) (F cur : Nat)
    (offs : List Nat) (vi : Nat) (hinv : DecInv dc s F cur offs vi)
    (hfit : cur + w.val ≤ s.length) :
    libssz_codec.decode.ContainerDecoder.decode_fixed_part inst dc ⦃ r dc' => ∃ v,
      r = .Ok (some v) ∧
      deserialize dsc ((bytes s.val).extract cur (cur + w.val)) = .ok (toV v) ∧
      DecInv dc' s F (cur + w.val) offs vi ⦄ := by
  apply WP.spec_mono (fixed_part_ok_with inst dsc toV (fun _ => True) w hfix hw
    (fun s' h => WP.spec_mono (hdec s' h) fun _ ⟨v, hr, hv⟩ => ⟨v, hr, hv, trivial⟩)
    dc s F cur offs vi hinv hfit)
  rintro ⟨r, dc'⟩ ⟨v, hr, hv, -, hinv'⟩
  exact ⟨v, hr, hv, hinv'⟩

/-! ### EthLib on `ExecutionPayload` -/

/-- EthLib reads `k` bytes as a `ByteVector[k]`. -/
theorem _root_.Libssz.Proofs.deserialize_byteVector_ok (k : Nat) (c : Bytes) (hc : c.size = k)
    (hk : k < 2 ^ 32) : deserialize (.byteVector k) c = .ok (.bytes c) := by
  have hlt : ¬ (k ≥ 2 ^ (8 * bytesPerOffset)) := by rw [bytesPerOffset]; omega
  simp only [deserialize, hc, hlt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- EthLib reads `k` bytes as a `uint` of `k` bytes. -/
theorem _root_.Libssz.Proofs.deserialize_uint_ok (k : Nat) (c : Bytes) (hc : c.size = k) :
    deserialize (.uint k) c = .ok (.uint (readUint c 0 k)) := by
  rw [deserialize.eq_def]; simp only [hc, bne_self_eq_false]; rfl

/-- **`deserialize` of an execution payload in EthLib**: the length of the fixed part, the
three offsets, then the fields in order. Its fixed fields cannot fail. -/
private theorem eth_decode_ep (data : Bytes) (hsz : data.size < 2 ^ 32) :
    deserialize (.container epNames epFields) data =
      if data.size < 512 then .error (.scopeTooSmall 512 data.size) else
      if readUint data 436 4 ≠ 512 then .error (.firstOffset 512 (readUint data 436 4)) else
      if readUint data 504 4 < 512 then .error (.offsetUnordered 512 (readUint data 504 4)) else
      if readUint data 508 4 < readUint data 504 4 then
        .error (.offsetUnordered (readUint data 504 4) (readUint data 508 4)) else
      if data.size < readUint data 508 4 then
        .error (.offsetPastScope (readUint data 508 4) data.size) else
      (do
        let a0 ← deserialize (.byteVector 32) (data.extract 0 32)
        let a1 ← deserialize (.byteVector 20) (data.extract 32 52)
        let a2 ← deserialize (.byteVector 32) (data.extract 52 84)
        let a3 ← deserialize (.byteVector 32) (data.extract 84 116)
        let a4 ← deserialize (.byteVector 256) (data.extract 116 372)
        let a5 ← deserialize (.byteVector 32) (data.extract 372 404)
        let a6 ← deserialize Desc.uint64 (data.extract 404 412)
        let a7 ← deserialize Desc.uint64 (data.extract 412 420)
        let a8 ← deserialize Desc.uint64 (data.extract 420 428)
        let a9 ← deserialize Desc.uint64 (data.extract 428 436)
        let a10 ← deserialize (.byteList 32) (data.extract 512 (readUint data 504 4))
        let a11 ← deserialize Desc.uint256 (data.extract 440 472)
        let a12 ← deserialize (.byteVector 32) (data.extract 472 504)
        let a13 ← deserialize (.list (.byteList 1073741824) 1048576)
          (data.extract (readUint data 504 4) (readUint data 508 4))
        let a14 ← deserialize (.list (.container wdNames wdFields) 16)
          (data.extract (readUint data 508 4) data.size)
        return .seq [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]) := by
  have hfs : Desc.fieldsFixedSize epFields = none := by
    simp [epFields, Desc.fieldsFixedSize, Desc.fixedSize]
  have hlw : Desc.leadingWidth epFields = 512 := by
    simp [epFields, Desc.leadingWidth, Desc.fixedSize, Desc.uint64, Desc.uint256,
      bytesPerOffset]
  conv_lhs => rw [deserialize]
  conv_lhs => rw [deserializeStruct]
  simp only [structSlots, show ¬ (data.size ≥ 2 ^ (8 * bytesPerOffset)) by
    simp [bytesPerOffset]; omega, ↓reduceIte, structBudget, hfs, hlw]
  by_cases h512 : data.size < 512
  · simp [h512]
  have hrs : readSlots epFields data 0 = .ok ([.inline (data.extract 0 32),
      .inline (data.extract 32 52), .inline (data.extract 52 84), .inline (data.extract 84 116),
      .inline (data.extract 116 372), .inline (data.extract 372 404),
      .inline (data.extract 404 412), .inline (data.extract 412 420),
      .inline (data.extract 420 428), .inline (data.extract 428 436),
      .body (readUint data 436 4), .inline (data.extract 440 472),
      .inline (data.extract 472 504), .body (readUint data 504 4),
      .body (readUint data 508 4)], 512) := by
    simp only [epFields, readSlots, Desc.fixedSize, Desc.uint64, Desc.uint256, bytesPerOffset,
      Nat.reduceAdd]
    simp [show ¬ (512 > data.size) by omega, show ¬ (508 > data.size) by omega,
      show ¬ (504 > data.size) by omega, show ¬ (472 > data.size) by omega,
      show ¬ (440 > data.size) by omega, show ¬ (436 > data.size) by omega,
      show ¬ (428 > data.size) by omega, show ¬ (420 > data.size) by omega,
      show ¬ (412 > data.size) by omega, show ¬ (404 > data.size) by omega,
      show ¬ (372 > data.size) by omega, show ¬ (116 > data.size) by omega,
      show ¬ (84 > data.size) by omega, show ¬ (52 > data.size) by omega,
      show ¬ (32 > data.size) by omega]
  simp only [h512, ↓reduceIte, hrs, ex_ok_bind, bodyStarts, List.isEmpty_cons, Bool.not_false]
  simp only [epFields]
  have hx : ∀ a b, b ≤ 512 → a ≤ b → (data.extract a b).size = b - a := by
    intro a b hb hab; simp only [ByteArray.size_extract]; omega
  have b0 := deserialize_byteVector_ok 32 _ (hx 0 32 (by omega) (by omega)) (by omega)
  have b1 := deserialize_byteVector_ok 20 _ (hx 32 52 (by omega) (by omega)) (by omega)
  have b2 := deserialize_byteVector_ok 32 _ (hx 52 84 (by omega) (by omega)) (by omega)
  have b3 := deserialize_byteVector_ok 32 _ (hx 84 116 (by omega) (by omega)) (by omega)
  have b4 := deserialize_byteVector_ok 256 _ (hx 116 372 (by omega) (by omega)) (by omega)
  have b5 := deserialize_byteVector_ok 32 _ (hx 372 404 (by omega) (by omega)) (by omega)
  have b6 : deserialize Desc.uint64 (data.extract 404 412) = _ :=
    deserialize_uint_ok 8 _ (hx 404 412 (by omega) (by omega))
  have b7 : deserialize Desc.uint64 (data.extract 412 420) = _ :=
    deserialize_uint_ok 8 _ (hx 412 420 (by omega) (by omega))
  have b8 : deserialize Desc.uint64 (data.extract 420 428) = _ :=
    deserialize_uint_ok 8 _ (hx 420 428 (by omega) (by omega))
  have b9 : deserialize Desc.uint64 (data.extract 428 436) = _ :=
    deserialize_uint_ok 8 _ (hx 428 436 (by omega) (by omega))
  have b11 : deserialize Desc.uint256 (data.extract 440 472) = _ :=
    deserialize_uint_ok 32 _ (hx 440 472 (by omega) (by omega))
  have b12 := deserialize_byteVector_ok 32 _ (hx 472 504 (by omega) (by omega)) (by omega)
  simp only [checkInline, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b11, b12, ex_ok_bind,
    structBodies_eq_takeSlots, bodyStarts, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    List.headD_cons]
  by_cases ho1 : readUint data 436 4 = 512
  swap
  · have : (readUint data 436 4 != 512) = true := by simpa using ho1
    simp only [this, ↓reduceIte, ne_eq, ho1, not_false_eq_true]
    rfl
  simp only [ho1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
  rw [offsetSpans_cons_cons, offsetSpans_cons_cons, offsetSpans_single]
  by_cases ho2 : readUint data 504 4 < 512
  · simp [ho2]
  by_cases ho3 : readUint data 508 4 < readUint data 504 4
  · simp [ho2, ho3]
  by_cases ho4 : data.size < readUint data 508 4
  · simp [ho2, ho3, ho4]
  simp only [ho2, ho3, ho4, ↓reduceIte, ex_ok_bind, pure, Except.pure, takeSlots]
  rw [show 512 + (readUint data 504 4 - 512) = readUint data 504 4 by omega,
    show readUint data 504 4 + (readUint data 508 4 - readUint data 504 4) =
      readUint data 508 4 by omega,
    show readUint data 508 4 + (data.size - readUint data 508 4) = data.size by omega]
  simp only [deserializeFields, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b11, b12, ex_ok_bind]
  generalize deserialize (Desc.byteList 32) (data.extract 512 (readUint data 504 4)) = r1
  generalize deserialize ((Desc.byteList 1073741824).list 1048576)
    (data.extract (readUint data 504 4) (readUint data 508 4)) = r2
  generalize deserialize ((Desc.container wdNames wdFields).list 16)
    (data.extract (readUint data 508 4) data.size) = r3
  cases r1 <;> cases r2 <;> cases r3 <;> rfl

private theorem ExecutionPayload.dec_is_fixed_size :
    libssz_types.verif_example.ExecutionPayload.Insts.LibsszDecodeSszDecode.is_fixed_size =
      ok false := by
  simp [libssz_types.verif_example.ExecutionPayload.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.U8.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.is_fixed_size]

private theorem SszVectorU8.dec_is_fixed_size :
    (libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode 256#usize
      libssz_codec.U8.Insts.LibsszDecodeSszDecode).is_fixed_size = ok true := by
  simp [libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.U8.Insts.LibsszDecodeSszDecode.is_fixed_size]

private theorem SszVectorU8.dec_fixed_size :
    (libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode 256#usize
      libssz_codec.U8.Insts.LibsszDecodeSszDecode).fixed_size = ok 256#usize := by
  simp only [libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.U8.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.U8.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

/-- **`ExecutionPayload` decode ≡ EthLib.** For every input shorter than 2³² bytes,
`ExecutionPayload::from_ssz_bytes` and EthLib accept the same inputs, with the same value, and
reject the same ones, with corresponding errors (`ErrMatch`; offset errors correspond only in
kind). -/
theorem ExecutionPayload.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.verif_example.ExecutionPayload.Insts.LibsszDecodeSszDecode.from_ssz_bytes s
      ⦃ r => Agrees epV r (deserialize (.container epNames epFields) (bytes s.val)) ⦄ := by
  rw [eth_decode_ep (bytes s.val) (by rw [bytes_size]; exact hs)]
  simp only [bytes_size]
  unfold libssz_types.verif_example.ExecutionPayload.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  rw [ExecutionPayload.dec_is_fixed_size, bind_ok, ite_eq_right (by decide)]
  -- The whole body is too deep for `simp` and `step` at the default recursion depth. The first
  -- 37 binds compute the length of the fixed part, 512, from constants: evaluate them one by one.
  refine WP.spec_bind (spec_of_eq (v := true) (by rfl)) ?_
  intro x0 hx0; subst hx0
  refine WP.spec_bind (spec_of_eq (v := 32#usize) (by rfl)) ?_
  intro x1 hx1; subst hx1
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 32#usize ?_)) ?_
  · rfl
  intro x2 hx2; subst hx2
  refine WP.spec_bind (spec_of_eq (v := true) (by rfl)) ?_
  intro x3 hx3; subst hx3
  refine WP.spec_bind (spec_of_eq (v := 20#usize) (by rfl)) ?_
  intro x4 hx4; subst hx4
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 52#usize ?_)) ?_
  · rfl
  intro x5 hx5; subst hx5
  refine WP.spec_bind (spec_of_eq (v := 32#usize) (by rfl)) ?_
  intro x6 hx6; subst hx6
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 84#usize ?_)) ?_
  · rfl
  intro x7 hx7; subst hx7
  refine WP.spec_bind (spec_of_eq (v := 32#usize) (by rfl)) ?_
  intro x8 hx8; subst hx8
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 116#usize ?_)) ?_
  · rfl
  intro x9 hx9; subst hx9
  refine WP.spec_bind (spec_of_eq (v := true) (by rfl)) ?_
  intro x10 hx10; subst hx10
  refine WP.spec_bind (spec_of_eq (v := 256#usize)
    (by rw [ite_eq_left rfl]; exact SszVectorU8.dec_fixed_size)) ?_
  intro x11 hx11; subst hx11
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 372#usize ?_)) ?_
  · rfl
  intro x12 hx12; subst hx12
  refine WP.spec_bind (spec_of_eq (v := 32#usize) (by rfl)) ?_
  intro x13 hx13; subst hx13
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 404#usize ?_)) ?_
  · rfl
  intro x14 hx14; subst hx14
  refine WP.spec_bind (spec_of_eq (v := true) (by rfl)) ?_
  intro x15 hx15; subst hx15
  refine WP.spec_bind (spec_of_eq (v := 8#usize) (by rfl)) ?_
  intro x16 hx16; subst hx16
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 412#usize ?_)) ?_
  · rfl
  intro x17 hx17; subst hx17
  refine WP.spec_bind (spec_of_eq (v := 8#usize) (by rfl)) ?_
  intro x18 hx18; subst hx18
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 420#usize ?_)) ?_
  · rfl
  intro x19 hx19; subst hx19
  refine WP.spec_bind (spec_of_eq (v := 8#usize) (by rfl)) ?_
  intro x20 hx20; subst hx20
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 428#usize ?_)) ?_
  · rfl
  intro x21 hx21; subst hx21
  refine WP.spec_bind (spec_of_eq (v := 8#usize) (by rfl)) ?_
  intro x22 hx22; subst hx22
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 436#usize ?_)) ?_
  · rfl
  intro x23 hx23; subst hx23
  refine WP.spec_bind (spec_of_eq (v := false) (by rfl)) ?_
  intro x24 hx24; subst hx24
  refine WP.spec_bind (spec_of_eq (v := 4#usize) (by rfl)) ?_
  intro x25 hx25; subst hx25
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 440#usize ?_)) ?_
  · rfl
  intro x26 hx26; subst hx26
  refine WP.spec_bind (spec_of_eq (v := 32#usize) (by rfl)) ?_
  intro x27 hx27; subst hx27
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 472#usize ?_)) ?_
  · rfl
  intro x28 hx28; subst hx28
  refine WP.spec_bind (spec_of_eq (v := 32#usize) (by rfl)) ?_
  intro x29 hx29; subst hx29
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 504#usize ?_)) ?_
  · rfl
  intro x30 hx30; subst hx30
  refine WP.spec_bind (spec_of_eq (v := false) (by rfl)) ?_
  intro x31 hx31; subst hx31
  refine WP.spec_bind (spec_of_eq (v := 4#usize) (by rfl)) ?_
  intro x32 hx32; subst hx32
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 508#usize ?_)) ?_
  · rfl
  intro x33 hx33; subst hx33
  refine WP.spec_bind (spec_of_eq (v := false) (by rfl)) ?_
  intro x34 hx34; subst hx34
  refine WP.spec_bind (spec_of_eq (v := 4#usize) (by rfl)) ?_
  intro x35 hx35; subst hx35
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 512#usize ?_)) ?_
  · rfl
  intro x36 hx36; subst hx36
  step with new.spec s 512#usize as ⟨ r0, hr0 ⟩
  have hsl : s.val.length = s.length := rfl
  have hl := Slice.len_val s
  rw [hsl]
  rcases r0 with cd | e0
  swap
  · -- the input is shorter than the fixed part
    obtain ⟨hlt, rfl⟩ := hr0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok, hlt, ↓reduceIte, Agrees]
    have := ErrMatch.fixedPart 512#usize s.len
    rw [hl] at this
    exact this
  obtain ⟨hF, hinv0⟩ := hr0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    show ¬ (s.length < 512) by omega, ↓reduceIte]
  -- field 0: always decodes
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize)
    (.byteVector 32) (fun a : Std.Array Std.U8 32#usize => .bytes (bytes a.val))
    32#usize rfl rfl (fun s' h => ArrayU8N.dec_ok 32#usize (by decide) s' h)
    cd s 512 0 [] 0 hinv0 (by scalar_tac) as ⟨ r1, d1, v0, hr1, hv0, hinv1 ⟩
  have e0 : deserialize (.byteVector 32) ((bytes s.val).extract 0 32) =
      .ok (.bytes (bytes v0.val)) := hv0
  clear hv0
  simp only [hr1, bind_ok]
  -- field 1: always decodes
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 20#usize)
    (.byteVector 20) (fun a : Std.Array Std.U8 20#usize => .bytes (bytes a.val))
    20#usize rfl rfl (fun s' h => ArrayU8N.dec_ok 20#usize (by decide) s' h)
    d1 s 512 32 [] 0 hinv1 (by scalar_tac) as ⟨ r2, d2, v1, hr2, hv1, hinv2 ⟩
  have e1 : deserialize (.byteVector 20) ((bytes s.val).extract 32 52) =
      .ok (.bytes (bytes v1.val)) := hv1
  clear hv1
  simp only [hr2, bind_ok]
  -- field 2: always decodes
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize)
    (.byteVector 32) (fun a : Std.Array Std.U8 32#usize => .bytes (bytes a.val))
    32#usize rfl rfl (fun s' h => ArrayU8N.dec_ok 32#usize (by decide) s' h)
    d2 s 512 52 [] 0 hinv2 (by scalar_tac) as ⟨ r3, d3, v2, hr3, hv2, hinv3 ⟩
  have e2 : deserialize (.byteVector 32) ((bytes s.val).extract 52 84) =
      .ok (.bytes (bytes v2.val)) := hv2
  clear hv2
  simp only [hr3, bind_ok]
  -- field 3: always decodes
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize)
    (.byteVector 32) (fun a : Std.Array Std.U8 32#usize => .bytes (bytes a.val))
    32#usize rfl rfl (fun s' h => ArrayU8N.dec_ok 32#usize (by decide) s' h)
    d3 s 512 84 [] 0 hinv3 (by scalar_tac) as ⟨ r4, d4, v3, hr4, hv3, hinv4 ⟩
  have e3 : deserialize (.byteVector 32) ((bytes s.val).extract 84 116) =
      .ok (.bytes (bytes v3.val)) := hv3
  clear hv3
  simp only [hr4, bind_ok]
  -- field 4: always decodes
  step with fixed_part_ok (libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode 256#usize
      libssz_codec.U8.Insts.LibsszDecodeSszDecode) (.byteVector 256)
    (fun v : libssz_types.vector.SszVector Std.U8 256#usize => .bytes (bytes v.val)) 256#usize
    SszVectorU8.dec_is_fixed_size SszVectorU8.dec_fixed_size
    (fun s' h => SszVectorU8.bytes_ok s' h)
    d4 s 512 116 [] 0 hinv4 (by scalar_tac) as ⟨ r5, d5, v4, hr5, hv4, hinv5 ⟩
  have e4 : deserialize (.byteVector 256) ((bytes s.val).extract 116 372) =
      .ok (.bytes (bytes v4.val)) := hv4
  clear hv4
  simp only [hr5, bind_ok]
  -- field 5: always decodes
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize)
    (.byteVector 32) (fun a : Std.Array Std.U8 32#usize => .bytes (bytes a.val))
    32#usize rfl rfl (fun s' h => ArrayU8N.dec_ok 32#usize (by decide) s' h)
    d5 s 512 372 [] 0 hinv5 (by scalar_tac) as ⟨ r6, d6, v5, hr6, hv5, hinv6 ⟩
  have e5 : deserialize (.byteVector 32) ((bytes s.val).extract 372 404) =
      .ok (.bytes (bytes v5.val)) := hv5
  clear hv5
  simp only [hr6, bind_ok]
  -- field 6: always decodes
  step with fixed_part_ok libssz_codec.U64.Insts.LibsszDecodeSszDecode Desc.uint64
    (fun x : Std.U64 => .uint x.val) 8#usize rfl rfl (fun s' h => U64.dec_ok s' h)
    d6 s 512 404 [] 0 hinv6 (by scalar_tac) as ⟨ r7, d7, v6, hr7, hv6, hinv7 ⟩
  have e6 : deserialize (Desc.uint64) ((bytes s.val).extract 404 412) = .ok (.uint v6.val) := hv6
  clear hv6
  simp only [hr7, bind_ok]
  -- field 7: always decodes
  step with fixed_part_ok libssz_codec.U64.Insts.LibsszDecodeSszDecode Desc.uint64
    (fun x : Std.U64 => .uint x.val) 8#usize rfl rfl (fun s' h => U64.dec_ok s' h)
    d7 s 512 412 [] 0 hinv7 (by scalar_tac) as ⟨ r8, d8, v7, hr8, hv7, hinv8 ⟩
  have e7 : deserialize (Desc.uint64) ((bytes s.val).extract 412 420) = .ok (.uint v7.val) := hv7
  clear hv7
  simp only [hr8, bind_ok]
  -- field 8: always decodes
  step with fixed_part_ok libssz_codec.U64.Insts.LibsszDecodeSszDecode Desc.uint64
    (fun x : Std.U64 => .uint x.val) 8#usize rfl rfl (fun s' h => U64.dec_ok s' h)
    d8 s 512 420 [] 0 hinv8 (by scalar_tac) as ⟨ r9, d9, v8, hr9, hv8, hinv9 ⟩
  have e8 : deserialize (Desc.uint64) ((bytes s.val).extract 420 428) = .ok (.uint v8.val) := hv8
  clear hv8
  simp only [hr9, bind_ok]
  -- field 9: always decodes
  step with fixed_part_ok libssz_codec.U64.Insts.LibsszDecodeSszDecode Desc.uint64
    (fun x : Std.U64 => .uint x.val) 8#usize rfl rfl (fun s' h => U64.dec_ok s' h)
    d9 s 512 428 [] 0 hinv9 (by scalar_tac) as ⟨ r10, d10, v9, hr10, hv9, hinv10 ⟩
  have e9 : deserialize (Desc.uint64) ((bytes s.val).extract 428 436) = .ok (.uint v9.val) := hv9
  clear hv9
  simp only [hr10, bind_ok]
  -- field 10, `extra_data`: the first offset
  step with decode_fixed_part.first_spec
    (libssz_types.list.SszList.Insts.LibsszDecodeSszDecode 32#usize
      libssz_codec.U8.Insts.LibsszDecodeSszDecode) rfl
    d10 s 512 436 0 hinv10 (by omega) (by omega) as ⟨ r11, d11, hr11 ⟩
  have hfp10 : d10.fixed_part_len.val = 512 := hinv10.2.1
  rcases r11 with o11 | e11
  swap
  · obtain ⟨hne, g, hg, rfl⟩ := hr11
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, Agrees]
    have := ErrMatch.firstOffsetAt d10.fixed_part_len g
    rw [hfp10, hg] at this
    exact this
  obtain ⟨rfl, ho1, hinv11⟩ := hr11
  simp only [bind_ok]
  -- field 11, `base_fee_per_gas`: 32 bytes
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize)
    (.byteVector 32) (fun a : Std.Array Std.U8 32#usize => .bytes (bytes a.val)) 32#usize rfl rfl
    (fun s' h => ArrayU8N.dec_ok 32#usize (by decide) s' h)
    d11 s 512 440 [512] 0 hinv11 (by scalar_tac) as ⟨ r12, d12, v11, hr12, hv11, hinv12 ⟩
  have e11b : deserialize (.byteVector 32) ((bytes s.val).extract 440 472) =
    .ok (.bytes (bytes v11.val)) := hv11
  clear hv11
  simp only [hr12, bind_ok]
  -- field 12, `block_hash`
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize)
    (.byteVector 32) (fun a : Std.Array Std.U8 32#usize => .bytes (bytes a.val)) 32#usize rfl rfl
    (fun s' h => ArrayU8N.dec_ok 32#usize (by decide) s' h)
    d12 s 512 472 [512] 0 hinv12 (by scalar_tac) as ⟨ r13, d13, v12, hr13, hv12, hinv13 ⟩
  have e12 : deserialize (.byteVector 32) ((bytes s.val).extract 472 504) =
    .ok (.bytes (bytes v12.val)) := hv12
  clear hv12
  simp only [hr13, bind_ok]
  -- field 13, `transactions`: the second offset
  step with decode_fixed_part.next_spec
    (libssz_types.list.SszList.Insts.LibsszDecodeSszDecode 1048576#usize
      (libssz_types.list.SszList.Insts.LibsszDecodeSszDecode 1073741824#usize
        libssz_codec.U8.Insts.LibsszDecodeSszDecode)) rfl
    d13 s 512 504 [512] 0 hinv13 (by simp) (by omega) (by simp; scalar_tac)
    as ⟨ r14, d14, hr14 ⟩
  simp only [List.getLast_singleton] at hr14
  rcases r14 with o14 | e14
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [ho1, ne_eq, not_true_eq_false, ↓reduceIte]
    rcases hr14 with ⟨hlt, rfl⟩ | ⟨hge, hgt, a', b', rfl⟩
    · simp only [hlt, ↓reduceIte, Agrees]
      exact ErrMatch.offsetTable _ _ (Or.inl rfl) (Or.inl ⟨_, _, rfl⟩)
    · simp only [show ¬ (readUint (bytes s.val) 504 4 < 512) by omega, ↓reduceIte]
      by_cases h3 : readUint (bytes s.val) 508 4 < readUint (bytes s.val) 504 4
      · simp only [h3, ↓reduceIte, Agrees]
        exact ErrMatch.offsetTable _ _ (Or.inr ⟨_, _, rfl⟩) (Or.inl ⟨_, _, rfl⟩)
      · simp only [h3, show s.length < readUint (bytes s.val) 508 4 by omega, ↓reduceIte, Agrees]
        exact ErrMatch.offsetTable _ _ (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩)
  obtain ⟨rfl, hmono2, hle2, hinv14⟩ := hr14
  simp only [bind_ok]
  -- field 14, `withdrawals`: the third offset
  step with decode_fixed_part.next_spec
    (libssz_types.list.SszList.Insts.LibsszDecodeSszDecode 16#usize
      libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode) rfl
    d14 s 512 508 [512, readUint (bytes s.val) 504 4] 0 hinv14 (by simp) (by omega)
    (by simp; scalar_tac) as ⟨ r15, d15, hr15 ⟩
  rw [show [512, readUint (bytes s.val) 504 4].getLast (by simp) = readUint (bytes s.val) 504 4
    from rfl] at hr15
  rcases r15 with o15 | e15
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [ho1, ne_eq, not_true_eq_false, ↓reduceIte,
      show ¬ (readUint (bytes s.val) 504 4 < 512) by omega]
    rcases hr15 with ⟨hlt, rfl⟩ | ⟨hge, hgt, a', b', rfl⟩
    · simp only [hlt, ↓reduceIte, Agrees]
      exact ErrMatch.offsetTable _ _ (Or.inl rfl) (Or.inl ⟨_, _, rfl⟩)
    · simp only [show ¬ (readUint (bytes s.val) 508 4 < readUint (bytes s.val) 504 4) by omega,
        hgt, ↓reduceIte, Agrees]
      exact ErrMatch.offsetTable _ _ (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩)
  obtain ⟨rfl, hmono3, hle3, hinv15⟩ := hr15
  simp only [bind_ok]
  -- the fixed fields and the offsets on EthLib's side
  have e11 : deserialize Desc.uint256 ((bytes s.val).extract 440 472) =
      .ok (.uint (leValue UScalar.val v11.val)) := by
    have hsz : ((bytes s.val).extract 440 472).size = 32 := by simp [bytes_size]; omega
    rw [deserialize_byteVector_ok 32 _ hsz (by decide)] at e11b
    simp only [Except.ok.injEq, Value.bytes.injEq] at e11b
    rw [show Desc.uint256 = .uint 32 from rfl, deserialize_uint_ok 32 _ hsz, e11b,
      readUint_bytes_of_length v11.val 32 (by simp)]
  simp only [ho1, ne_eq, not_true_eq_false, ↓reduceIte,
    show ¬ (readUint (bytes s.val) 504 4 < 512) by omega,
    show ¬ (readUint (bytes s.val) 508 4 < readUint (bytes s.val) 504 4) by omega,
    show ¬ (s.length < readUint (bytes s.val) 508 4) by omega,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e11, e12, ex_ok_bind]
  -- the variable-part pass: the fixed fields are already decoded
  step with decode_variable_part.fixed_spec
    (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize) rfl _ v0 as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 20#usize) rfl _ v1 as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize) rfl _ v2 as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize) rfl _ v3 as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    (libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode 256#usize
      libssz_codec.U8.Insts.LibsszDecodeSszDecode) SszVectorU8.dec_is_fixed_size _ v4
    as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize) rfl _ v5 as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    libssz_codec.U64.Insts.LibsszDecodeSszDecode rfl _ v6 as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    libssz_codec.U64.Insts.LibsszDecodeSszDecode rfl _ v7 as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    libssz_codec.U64.Insts.LibsszDecodeSszDecode rfl _ v8 as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    libssz_codec.U64.Insts.LibsszDecodeSszDecode rfl _ v9 as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  -- `extra_data`: the body between the first two offsets
  step with decode_variable_part.var_spec
    (libssz_types.list.SszList.Insts.LibsszDecodeSszDecode 32#usize
      libssz_codec.U8.Insts.LibsszDecodeSszDecode) (.byteList 32)
    (fun l : libssz_types.list.SszList Std.U8 32#usize => .bytes (bytes l.val)) rfl
    (fun s' hs' => SszListU8.byteList_spec 32#usize s' hs') _ none s 512 _
    [512, readUint (bytes s.val) 504 4, readUint (bytes s.val) 508 4] 0 hinv15 hs (by simp)
    (readUint (bytes s.val) 504 4) (by simp) (by simp; omega) (by omega)
    as ⟨ q, dq, hq, hinvq ⟩
  simp only [List.getElem_cons_zero] at hq
  rcases q with w10 | e
  swap
  · obtain ⟨e', he', hm⟩ := Agrees.err_eq hq
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [he', ex_error_bind, Agrees]
    exact hm
  simp only [Agrees.ok_eq hq, ex_ok_bind, bind_ok]
  clear hq
  step with decode_variable_part.fixed_spec
    (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize) rfl _ v11 as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize) rfl _ v12 as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  -- `transactions`: the body between the last two offsets
  step with decode_variable_part.var_spec
    (libssz_types.list.SszList.Insts.LibsszDecodeSszDecode 1048576#usize
      (libssz_types.list.SszList.Insts.LibsszDecodeSszDecode 1073741824#usize
        libssz_codec.U8.Insts.LibsszDecodeSszDecode)) (.list (.byteList 1073741824) 1048576)
    (fun l : libssz_types.list.SszList (libssz_types.list.SszList Std.U8 1073741824#usize)
      1048576#usize => .seq (l.val.map fun t => .bytes (bytes t.val))) rfl
    (fun s' hs' => SszList.from_ssz_bytes.spec 1048576#usize _ (.byteList (1073741824#usize).val)
      (fun t : libssz_types.list.SszList Std.U8 1073741824#usize => .bytes (bytes t.val))
      (fun s hs => decode_var_list.spec _ _ _ rfl rfl
        (fun s hs => SszListU8.byteList_spec _ s hs) s _ hs) s' hs') _ none s 512 _
    [512, readUint (bytes s.val) 504 4, readUint (bytes s.val) 508 4] 1 hinvq hs (by simp)
    (readUint (bytes s.val) 508 4) (by simp) (by simp; omega) (by omega)
    as ⟨ q, dq', hq, hinvq' ⟩
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hq
  rcases q with w13 | e
  swap
  · obtain ⟨e', he', hm⟩ := Agrees.err_eq hq
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [he', ex_error_bind, Agrees]
    exact hm
  simp only [Agrees.ok_eq hq, ex_ok_bind, bind_ok]
  clear hq
  -- `withdrawals`: the body from the last offset to the end
  step with decode_variable_part.var_spec
    (libssz_types.list.SszList.Insts.LibsszDecodeSszDecode 16#usize
      libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode)
    (.list (.container wdNames wdFields) 16)
    (fun l : libssz_types.list.SszList libssz_types.verif_example.Withdrawal 16#usize =>
      .seq (l.val.map wdV)) rfl
    (fun s' hs' => SszList.from_ssz_bytes.spec 16#usize _ (.container wdNames wdFields) wdV
      (fun s hs => Withdrawal.decode_list.spec s 16#usize hs) s' hs') _ none s 512 _
    [512, readUint (bytes s.val) 504 4, readUint (bytes s.val) 508 4] 2 hinvq' hs (by simp)
    s.length (by simp) (by simp; omega) (le_refl _)
    as ⟨ q, dq'', hq, _ ⟩
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hq
  rcases q with w14 | e
  swap
  · obtain ⟨e', he', hm⟩ := Agrees.err_eq hq
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [he', ex_error_bind, Agrees]
    exact hm
  simp only [Agrees.ok_eq hq, ex_ok_bind, bind_ok, WP.spec_ok, Agrees, Except.pure, epV]

end Libssz.SszTypes
