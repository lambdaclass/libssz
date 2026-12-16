module
public import Libssz.SszTypes.Proofs.PayloadCodec
public import Libssz.SszTypes.Proofs.ProgressiveContainers

@[expose] public section

/-!
# The encode and decode of `ExecutionPayloadBid` (heze), a progressive container

EIP-7495 encodes a progressive container exactly as a container of the same fields.
The derived `SszEncode` and `SszDecode` ignore `#[ssz(progressive_container)]`, so they write and
read the same bytes as for a container: the 226-byte fixed part, with the offset of
`blob_kzg_commitments`, then the commitments.

The encode needs a 2-byte bitvector and a total under 2³² bytes.
`from_ssz_bytes` agrees with EthLib on every input under 4 GiB (`ErrMatch`), and what it accepts
has canonical bitvector bytes, so it can be encoded back.
-/

open Aeneas Aeneas.Std Result
open Libssz.Proofs
open EthLib.Serialization.Ssz

namespace Libssz.SszTypes

/-! ## Helpers -/

/-- EIP-7495: a progressive container serializes as the container of the same fields. -/
private theorem serialize_progressiveContainer (active : List Bool) (names : List String)
    (fields : List Desc) (values : List Value) :
    serialize (.progressiveContainer active names fields) (.seq values) =
      serialize (.container names fields) (.seq values) := by
  rw [serialize, serialize]

/-- EIP-7495: a progressive container deserializes as the container of the same fields. -/
private theorem deserialize_progressiveContainer (active : List Bool) (names : List String)
    (fields : List Desc) (data : Bytes) :
    deserialize (.progressiveContainer active names fields) data =
      deserialize (.container names fields) data := by
  rw [deserialize, deserialize]

private theorem kzg_concat_size (l : List (Std.Array Std.U8 48#usize)) :
    (concatParts (l.map fun a => bytes a.val)).size = 48 * l.length := by
  rw [concatParts_size 48 _ (by simp only [List.mem_map]; rintro _ ⟨a, _, rfl⟩; simp)]
  simp [Nat.mul_comm]


/-! ### The fields of the bid that `ExecutionPayload` lacks -/

/-- `ProgressiveList<[u8; 48]>::ssz_append` appends the 48-byte commitments, with no bound on
their number. -/
private theorem ProgressiveListKzg.bytes_spec
    (l : libssz_types.progressive_list.ProgressiveList (Std.Array Std.U8 48#usize))
    (b : alloc.vec.Vec Std.U8)
    (h : b.length + (concatParts (l.val.map fun a => bytes a.val)).size ≤ Usize.max) :
    (libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode
      (libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode 48#usize)).ssz_append l b ⦃ b' =>
      bytes b'.val = bytes b.val ++ concatParts (l.val.map fun a => bytes a.val) ⦄ := by
  show libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append _ l b
    ⦃ _ ⦄
  unfold libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
  rw [kzg_concat_size] at h
  unfold libssz_types.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.ssz_append
    libssz_codec.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode,
    libssz_merkle.ArrayU8N.Insts.LibsszEncodeSszEncode,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size, step_simps]
  unfold libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice
  simp only [↓reduceIte, step_simps]
  step as ⟨ plano, hplano, hplanol ⟩
  · simp [alloc.vec.Vec.deref] at *; scalar_tac
  step as ⟨ buf', hbuf' ⟩
  · simp [alloc.vec.Vec.deref] at *; scalar_tac
  rw [hbuf', bytes_append, hplano, bytes_flatten]; simp [alloc.vec.Vec.deref]

private theorem ProgressiveListKzg.encoded_len
    (l : libssz_types.progressive_list.ProgressiveList (Std.Array Std.U8 48#usize))
    (h : 48 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.encoded_len
      (libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode 48#usize) l ⦃ n =>
      n.val = 48 * l.length ⦄ := by
  unfold libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.encoded_len
    libssz_types.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.encoded_len
    libssz_codec.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.encoded_len
  simp only [libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode,
    libssz_merkle.ArrayU8N.Insts.LibsszEncodeSszEncode,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok, ↓reduceIte]
  step as ⟨ n, hn ⟩
  scalar_tac

private theorem SszBitvector16.byte_len :
    libssz_types.bitvector.SszBitvector.BYTE_LEN 16#usize = ok 2#usize := by
  unfold libssz_types.bitvector.SszBitvector.BYTE_LEN
  apply ok_of_spec
  step as ⟨ bl, hbl ⟩
  apply UScalar.eq_of_val_eq
  rw [hbl]
  decide

private theorem SszBitvector16.fixed_size :
    (libssz_types.bitvector.SszBitvector.Insts.LibsszEncodeSszEncode 16#usize).fixed_size =
      ok 2#usize :=
  SszBitvector16.byte_len

private theorem SszBitvector16.write_spec (x : libssz_types.bitvector.SszBitvector 16#usize)
    (hb : x.bytes.length = 2) (out : Slice Std.U8) (ho : out.length = 2) :
    libssz_types.bitvector.SszBitvector.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out
      ⦃ out' => bytes out'.val = bytes x.bytes.val ⦄ := by
  unfold libssz_types.bitvector.SszBitvector.Insts.LibsszEncodeSszEncode.ssz_write_fixed
  simp only [libssz_types.smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref,
    Libssz.SmallVecModel.deref, bind_ok]
  rw [Libssz.Merkle.copy_from_slice_eq _ _ _ (by
    simp only [Slice.length, alloc.vec.Vec.deref, Slice.from_val] at ho ⊢
    simp only [alloc.vec.Vec.length] at hb
    omega), WP.spec_ok]
  simp [alloc.vec.Vec.deref]

private theorem ExecutionPayloadBid.encoded_len.spec
    (x : libssz_types.verif_example.ExecutionPayloadBid)
    (h : 226 + 48 * x.blob_kzg_commitments.length ≤ Usize.max) :
    libssz_types.verif_example.ExecutionPayloadBid.Insts.LibsszEncodeSszEncode.encoded_len x
      ⦃ _ => True ⦄ := by
  unfold libssz_types.verif_example.ExecutionPayloadBid.Insts.LibsszEncodeSszEncode.encoded_len
  simp only [libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_types.bitvector.SszBitvector.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_types.bitvector.SszBitvector.Insts.LibsszEncodeSszEncode.fixed_size,
    SszBitvector16.byte_len, bind_ok, ↓reduceIte, Bool.false_eq_true]
  step*
  step with ProgressiveListKzg.encoded_len x.blob_kzg_commitments (by omega) as ⟨ e, he ⟩
  step*


/-! ### Decode: EthLib's side -/

private theorem deserialize_bitVector16_ok (c : Bytes) (hc : c.size = 2) :
    deserialize (.bitVector 16) c = .ok (.bits (unpackBits c 16)) := by
  simp only [deserialize, hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **`deserialize` of a bid in EthLib**: the length of the fixed part, the one offset, then the
fields in order. Its fixed fields cannot fail. -/
private theorem eth_decode_epb (data : Bytes) (hsz : data.size < 2 ^ 32) :
    deserialize (.container epbNames epbFields) data =
      if data.size < 226 then .error (.scopeTooSmall 226 data.size) else
      if readUint data 188 4 ≠ 226 then .error (.firstOffset 226 (readUint data 188 4)) else
      (do
        let a0 ← deserialize (.byteVector 32) (data.extract 0 32)
        let a1 ← deserialize (.byteVector 32) (data.extract 32 64)
        let a2 ← deserialize (.byteVector 32) (data.extract 64 96)
        let a3 ← deserialize (.byteVector 32) (data.extract 96 128)
        let a4 ← deserialize (.byteVector 20) (data.extract 128 148)
        let a5 ← deserialize Desc.uint64 (data.extract 148 156)
        let a6 ← deserialize Desc.uint64 (data.extract 156 164)
        let a7 ← deserialize Desc.uint64 (data.extract 164 172)
        let a8 ← deserialize Desc.uint64 (data.extract 172 180)
        let a9 ← deserialize Desc.uint64 (data.extract 180 188)
        let a10 ← deserialize (.progressiveList (.byteVector 48) none)
          (data.extract 226 data.size)
        let a11 ← deserialize (.byteVector 32) (data.extract 192 224)
        let a12 ← deserialize (.bitVector 16) (data.extract 224 226)
        return .seq [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]) := by
  have hfs : Desc.fieldsFixedSize epbFields = none := by
    simp [epbFields, Desc.fieldsFixedSize, Desc.fixedSize]
  have hlw : Desc.leadingWidth epbFields = 226 := by
    simp [epbFields, Desc.leadingWidth, Desc.fixedSize, Desc.uint64, bytesPerOffset]
  conv_lhs => rw [deserialize]
  conv_lhs => rw [deserializeStruct]
  simp only [structSlots, show ¬ (data.size ≥ 2 ^ (8 * bytesPerOffset)) by
    simp [bytesPerOffset]; omega, ↓reduceIte, structBudget, hfs, hlw]
  by_cases h226 : data.size < 226
  · simp [h226]
  have hrs : readSlots epbFields data 0 = .ok ([.inline (data.extract 0 32),
      .inline (data.extract 32 64), .inline (data.extract 64 96), .inline (data.extract 96 128),
      .inline (data.extract 128 148), .inline (data.extract 148 156),
      .inline (data.extract 156 164), .inline (data.extract 164 172),
      .inline (data.extract 172 180), .inline (data.extract 180 188),
      .body (readUint data 188 4), .inline (data.extract 192 224),
      .inline (data.extract 224 226)], 226) := by
    simp only [epbFields, readSlots, Desc.fixedSize, Desc.uint64, bytesPerOffset,
      Nat.reduceAdd]
    simp [show ¬ (226 > data.size) by omega, show ¬ (224 > data.size) by omega,
      show ¬ (192 > data.size) by omega, show ¬ (188 > data.size) by omega,
      show ¬ (180 > data.size) by omega, show ¬ (172 > data.size) by omega,
      show ¬ (164 > data.size) by omega, show ¬ (156 > data.size) by omega,
      show ¬ (148 > data.size) by omega, show ¬ (128 > data.size) by omega,
      show ¬ (96 > data.size) by omega, show ¬ (64 > data.size) by omega,
      show ¬ (32 > data.size) by omega]
  simp only [h226, ↓reduceIte, hrs, ex_ok_bind, bodyStarts, List.isEmpty_cons, Bool.not_false]
  simp only [epbFields]
  have hx : ∀ a b, b ≤ 226 → a ≤ b → (data.extract a b).size = b - a := by
    intro a b hb hab; simp only [Array.size_extract]; omega
  have b0 := deserialize_byteVector_ok 32 _ (hx 0 32 (by omega) (by omega)) (by omega)
  have b1 := deserialize_byteVector_ok 32 _ (hx 32 64 (by omega) (by omega)) (by omega)
  have b2 := deserialize_byteVector_ok 32 _ (hx 64 96 (by omega) (by omega)) (by omega)
  have b3 := deserialize_byteVector_ok 32 _ (hx 96 128 (by omega) (by omega)) (by omega)
  have b4 := deserialize_byteVector_ok 20 _ (hx 128 148 (by omega) (by omega)) (by omega)
  have b5 : deserialize Desc.uint64 (data.extract 148 156) = _ :=
    deserialize_uint_ok 8 _ (hx 148 156 (by omega) (by omega))
  have b6 : deserialize Desc.uint64 (data.extract 156 164) = _ :=
    deserialize_uint_ok 8 _ (hx 156 164 (by omega) (by omega))
  have b7 : deserialize Desc.uint64 (data.extract 164 172) = _ :=
    deserialize_uint_ok 8 _ (hx 164 172 (by omega) (by omega))
  have b8 : deserialize Desc.uint64 (data.extract 172 180) = _ :=
    deserialize_uint_ok 8 _ (hx 172 180 (by omega) (by omega))
  have b9 : deserialize Desc.uint64 (data.extract 180 188) = _ :=
    deserialize_uint_ok 8 _ (hx 180 188 (by omega) (by omega))
  have b11 := deserialize_byteVector_ok 32 _ (hx 192 224 (by omega) (by omega)) (by omega)
  have b12 := deserialize_bitVector16_ok _ (hx 224 226 (by omega) (by omega))
  simp only [checkInline, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b11, b12, ex_ok_bind,
    structBodies, bodyStarts, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    List.headD_cons]
  by_cases ho1 : readUint data 188 4 = 226
  swap
  · have : (readUint data 188 4 != 226) = true := by simpa using ho1
    simp only [this, ↓reduceIte, ne_eq, ho1, not_false_eq_true]
    rfl
  simp only [ho1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
  rw [offsetSpans_single]
  simp only [h226, ↓reduceIte, ex_ok_bind, pure, Except.pure, takeSlots]
  rw [show 226 + (data.size - 226) = data.size by omega]
  simp only [deserializeFields, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b11, b12, ex_ok_bind]
  generalize deserialize ((Desc.byteVector 48).progressiveList none)
    (data.extract 226 data.size) = r1
  cases r1 <;> rfl


/-! ### Decode: libssz's side -/

private theorem ExecutionPayloadBid.dec_is_fixed_size :
    libssz_types.verif_example.ExecutionPayloadBid.Insts.LibsszDecodeSszDecode.is_fixed_size =
      ok false := by
  simp [libssz_types.verif_example.ExecutionPayloadBid.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.is_fixed_size]

/-- `SszBitvector<16>` on 2 bytes: it succeeds, with EthLib's value and canonical bytes. -/
private theorem SszBitvector16.dec_ok (s : Slice Std.U8) (h : s.length = 2) :
    libssz_types.bitvector.SszBitvector.Insts.LibsszDecodeSszDecode.from_ssz_bytes 16#usize s
      ⦃ r => ∃ v, r = .Ok v ∧
        deserialize (.bitVector 16) (bytes s.val) = .ok (bvV v) ∧
        Canon (bytes v.bytes.val) 16 ⦄ := by
  apply WP.spec_mono (SszBitvector.from_ssz_bytes.spec (N := 16#usize) s)
  rintro r ⟨hr, hc⟩
  obtain ⟨v, rfl, hv⟩ :=
    Agrees.ok_of hr ⟨_, deserialize_bitVector16_ok _ (by rw [bytes_size]; exact h)⟩
  exact ⟨v, rfl, hv, hc v rfl⟩

/-- What libssz writes for a bid: the 226-byte fixed part (when the bitvector has 2 bytes), with
the offset of `blob_kzg_commitments`, then the 48-byte commitments. -/
def epbEnc (x : libssz_types.verif_example.ExecutionPayloadBid) : Bytes :=
  bytes x.parent_block_hash.val ++ bytes x.parent_block_root.val ++ bytes x.block_hash.val ++
    bytes x.prev_randao.val ++ bytes x.fee_recipient.val ++ uintBytes 8 x.gas_limit.val ++
    uintBytes 8 x.builder_index.val ++ uintBytes 8 x.slot.val ++ uintBytes 8 x.value.val ++
    uintBytes 8 x.execution_payment.val ++ uintBytes 4 226 ++
    bytes x.execution_requests_root.val ++ bytes x.inclusion_list_bits.bytes.val ++
    concatParts (x.blob_kzg_commitments.val.map fun a => bytes a.val)

/-- The size of `epbEnc x`: 226 bytes, and 48 per commitment. -/
theorem epbEnc_size (x : libssz_types.verif_example.ExecutionPayloadBid)
    (hb : x.inclusion_list_bits.bytes.length = 2) :
    (epbEnc x).size = 226 + 48 * x.blob_kzg_commitments.length := by
  simp only [epbEnc, Array.size_append, bytes_size, uintBytes_size, kzg_concat_size]
  simp only [alloc.vec.Vec.length] at hb ⊢
  simp [hb]

/-- **`ExecutionPayloadBid::ssz_append`** appends `epbEnc x`, for any number of commitments. -/
theorem ExecutionPayloadBid.ssz_append.bytes_spec
    (x : libssz_types.verif_example.ExecutionPayloadBid)
    (hb : x.inclusion_list_bits.bytes.length = 2) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + (epbEnc x).size ≤ Usize.max) :
    libssz_types.verif_example.ExecutionPayloadBid.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => bytes buf'.val = bytes buf.val ++ epbEnc x ⦄ := by
  have hsize := epbEnc_size x hb
  unfold libssz_types.verif_example.ExecutionPayloadBid.Insts.LibsszEncodeSszEncode.ssz_append
    libssz_types.verif_example.ExecutionPayloadBid.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed
    libssz_types.verif_example.ExecutionPayloadBid.Insts.LibsszEncodeSszEncode.is_fixed_size
  simp only [libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_types.bitvector.SszBitvector.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_types.bitvector.SszBitvector.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_types.bitvector.SszBitvector.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    libssz_codec.encode.SszEncode.ssz_has_write_fixed.default, SszBitvector16.byte_len,
    ite_self, bind_ok, ↓reduceIte, Bool.false_eq_true]
  simp only [libssz_types.libssz.encode.ContainerEncoder.with_capacity,
    libssz.encode.ContainerEncoder.with_capacity,
    libssz_types.libssz.encode.ContainerEncoder.append_fixed,
    libssz.encode.ContainerEncoder.append_fixed,
    libssz_types.libssz.encode.ContainerEncoder.append_variable,
    libssz.encode.ContainerEncoder.append_variable,
    libssz_types.libssz.encode.ContainerEncoder.finalize,
    libssz.encode.ContainerEncoder.finalize]
  step*
  have hkz := kzg_concat_size x.blob_kzg_commitments.val
  have hb' : (bytes x.inclusion_list_bits.bytes.val).size = 2 := by rw [bytes_size]; exact hb
  step with ExecutionPayloadBid.encoded_len.spec x (by omega) as ⟨ tot ⟩
  step with with_capacity.spec buf fixed_part_len tot (by scalar_tac)
    as ⟨ e0, back0, hinv0, hback0 ⟩
  rw [show fixed_part_len.val = 226 by scalar_tac] at hinv0
  step with ArrayU8N.append_fixed 32#usize (by decide) _ x.parent_block_hash _ 226 _ _ hinv0
    (by simp) as ⟨ e1, bk1, hinv1, hbk1 ⟩
  step with ArrayU8N.append_fixed 32#usize (by decide) _ x.parent_block_root _ 226 _ _ hinv1
    (by simp) as ⟨ e2, bk2, hinv2, hbk2 ⟩
  step with ArrayU8N.append_fixed 32#usize (by decide) _ x.block_hash _ 226 _ _ hinv2
    (by simp) as ⟨ e3, bk3, hinv3, hbk3 ⟩
  step with ArrayU8N.append_fixed 32#usize (by decide) _ x.prev_randao _ 226 _ _ hinv3
    (by simp) as ⟨ e4, bk4, hinv4, hbk4 ⟩
  step with ArrayU8N.append_fixed 20#usize (by decide) _ x.fee_recipient _ 226 _ _ hinv4
    (by simp) as ⟨ e5, bk5, hinv5, hbk5 ⟩
  step with U64.append_fixed _ x.gas_limit _ 226 _ _ hinv5 (by simp [uintBytes_size])
    as ⟨ e6, bk6, hinv6, hbk6 ⟩
  step with U64.append_fixed _ x.builder_index _ 226 _ _ hinv6 (by simp [uintBytes_size])
    as ⟨ e7, bk7, hinv7, hbk7 ⟩
  step with U64.append_fixed _ x.slot _ 226 _ _ hinv7 (by simp [uintBytes_size])
    as ⟨ e8, bk8, hinv8, hbk8 ⟩
  step with U64.append_fixed _ x.value _ 226 _ _ hinv8 (by simp [uintBytes_size])
    as ⟨ e9, bk9, hinv9, hbk9 ⟩
  step with U64.append_fixed _ x.execution_payment _ 226 _ _ hinv9 (by simp [uintBytes_size])
    as ⟨ e10, bk10, hinv10, hbk10 ⟩
  step with append_variable.spec _ _ ProgressiveListKzg.bytes_spec _ x.blob_kzg_commitments _ 226
    _ _ hinv10 (by simp [uintBytes_size])
    (by rw [hinv10.length]; simp only [alloc.vec.Vec.length] at h hsize ⊢; simp at hkz ⊢; omega)
    as ⟨ e11, bk11, hinv11, hbk11 ⟩
  step with ArrayU8N.append_fixed 32#usize (by decide) _ x.execution_requests_root _ 226 _ _
    hinv11 (by simp [uintBytes_size]) as ⟨ e12, bk12, hinv12, hbk12 ⟩
  step with append_fixed.spec_write _
    (fun v : libssz_types.bitvector.SszBitvector 16#usize => bytes v.bytes.val) 2#usize
    SszBitvector16.fixed_size rfl _ x.inclusion_list_bits _ 226 _ _ hb'
    (fun out ho => SszBitvector16.write_spec x.inclusion_list_bits hb out ho) hinv12
    (by simp [uintBytes_size, hb']) as ⟨ e13, bk13, hinv13, hbk13 ⟩
  step with finalize.spec _ _ 226 _ _ hinv13 (by simp [uintBytes_size, hb']) as ⟨ ce, hce ⟩
  simp only [hback0, hbk1, hbk2, hbk3, hbk4, hbk5, hbk6, hbk7, hbk8, hbk9, hbk10, hbk11, hbk12,
    hbk13]
  apply Array.toList_inj.mp
  simp only [bytes, Array.toList_append, hce, epbEnc, List.toList_toArray]
  simp

/-- What EthLib gives for a bid whose bitvector is canonical (at 16 bits, 2 bytes): `epbEnc x`,
if it is shorter than 2³² bytes. -/
theorem ExecutionPayloadBid.ethlib_encode (x : libssz_types.verif_example.ExecutionPayloadBid)
    (hc : Canon (bytes x.inclusion_list_bits.bytes.val) 16) (hsz : (epbEnc x).size < 2 ^ 32) :
    serialize (.progressiveContainer epbActive epbNames epbFields) (epbV x) = .ok (epbEnc x) := by
  have hb2 : x.inclusion_list_bits.bytes.length = 2 := by
    have := Canon.size hc; rw [bytes_size] at this; exact this
  have hsize := epbEnc_size x hb2
  have hb32 := fun a : Std.Array Std.U8 32#usize => ArrayU8N.ser' 32 32#usize rfl (by decide) a
  have hb20 := ArrayU8N.ser' 20 20#usize rfl (by decide) x.fee_recipient
  have hkS : serialize (.progressiveList (.byteVector 48) none)
      (.seq (x.blob_kzg_commitments.val.map fun a => .bytes (bytes a.val))) =
      .ok (concatParts (x.blob_kzg_commitments.val.map fun a => bytes a.val)) := by
    rw [serialize_progressiveList_eq_list]
    have := serialize_list_byteVector 48 x.blob_kzg_commitments.val.length
      (x.blob_kzg_commitments.val.map fun a => bytes a.val)
      (by simp only [List.mem_map]; rintro _ ⟨a, _, rfl⟩; simp) (by decide) (by simp)
      (by simp only [alloc.vec.Vec.length] at hsize hsz ⊢; simp; omega)
    simp only [List.map_map, List.length_map, Function.comp_def] at this ⊢
    exact this
  have hbvS : serialize (.bitVector 16) (bvV x.inclusion_list_bits) =
      .ok (bytes x.inclusion_list_bits.bytes.val) := by
    simp only [bvV]
    rw [show (16#usize : Std.Usize).val = 16 from rfl]
    simp only [serialize, unpackBits_size, beq_self_eq_true, ↓reduceIte]
    rw [hc]
  rw [epbV, serialize_progressiveContainer, serialize]
  simp only [serializeStruct, epbFields]
  rw [serializeFields_cons, hb32, ex_ok_bind, serializeFields_cons, hb32, ex_ok_bind,
    serializeFields_cons, hb32, ex_ok_bind, serializeFields_cons, hb32, ex_ok_bind,
    serializeFields_cons, hb20, ex_ok_bind,
    serializeFields_cons, U64.ser, ex_ok_bind, serializeFields_cons, U64.ser, ex_ok_bind,
    serializeFields_cons, U64.ser, ex_ok_bind, serializeFields_cons, U64.ser, ex_ok_bind,
    serializeFields_cons, U64.ser, ex_ok_bind, serializeFields_cons, hkS, ex_ok_bind,
    serializeFields_cons, hb32, ex_ok_bind, serializeFields_cons, hbvS, ex_ok_bind,
    serializeFields_nil]
  simp only [pure, Except.pure, ex_ok_bind]
  have hf : [Desc.byteVector 32, Desc.byteVector 32, Desc.byteVector 32, Desc.byteVector 32,
      Desc.byteVector 20, Desc.uint64, Desc.uint64, Desc.uint64, Desc.uint64, Desc.uint64,
      Desc.progressiveList (Desc.byteVector 48) none, Desc.byteVector 32,
      Desc.bitVector 16].map Desc.isFixed =
      [true, true, true, true, true, true, true, true, true, true, false, true, true] := by
    decide
  have hb2' : x.inclusion_list_bits.bytes.val.length = 2 := hb2
  rw [hf, assemble]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, headWidth, headWidthFrom, bodyWidth,
    bodyWidthFrom, headOf, headOfFrom, bodiesOf, bodiesOfFrom, ↓reduceIte, bytesPerOffset,
    Bool.false_eq_true, bytes_size, uintBytes_size, hb2']
  split
  · rename_i hc'
    exfalso
    simp [kzg_concat_size] at hc'
    simp only [alloc.vec.Vec.length] at hsize
    omega
  · simp [epbEnc, pure, Except.pure]

/-- **`ExecutionPayloadBid` encode ≡ EthLib** (total under 2³²). -/
theorem ExecutionPayloadBid.encode.agrees (x : libssz_types.verif_example.ExecutionPayloadBid)
    (hc : Canon (bytes x.inclusion_list_bits.bytes.val) 16) (buf : alloc.vec.Vec Std.U8)
    (hsz : (epbEnc x).size < 2 ^ 32) (h : buf.length + (epbEnc x).size ≤ Usize.max) :
    libssz_types.verif_example.ExecutionPayloadBid.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc,
        serialize (.progressiveContainer epbActive epbNames epbFields) (epbV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  have hb2 : x.inclusion_list_bits.bytes.length = 2 := by
    have := Canon.size hc; rw [bytes_size] at this; exact this
  apply WP.spec_mono (ExecutionPayloadBid.ssz_append.bytes_spec x hb2 buf h)
  intro buf' hb'
  exact ⟨_, ExecutionPayloadBid.ethlib_encode x hc hsz, hb'⟩

/-- **`ExecutionPayloadBid` decode ≡ EthLib.** For every input shorter than 2³² bytes,
`ExecutionPayloadBid::from_ssz_bytes` and EthLib accept the same inputs, with the same value,
and reject the same ones, with corresponding errors (`ErrMatch`; offset errors correspond only
in kind). What it accepts has canonical `inclusion_list_bits` bytes, as
`ExecutionPayloadBid.encode.agrees` requires: `epbV` reads only the 16 bits, so `Agrees` alone
does not fix the bytes. -/
theorem ExecutionPayloadBid.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.verif_example.ExecutionPayloadBid.Insts.LibsszDecodeSszDecode.from_ssz_bytes s
      ⦃ r => Agrees epbV r
        (deserialize (.progressiveContainer epbActive epbNames epbFields) (bytes s.val)) ∧
        ∀ x, r = .Ok x → Canon (bytes x.inclusion_list_bits.bytes.val) 16 ⦄ := by
  rw [deserialize_progressiveContainer, eth_decode_epb (bytes s.val) (by rw [bytes_size]; exact hs)]
  simp only [bytes_size]
  unfold
    libssz_types.verif_example.ExecutionPayloadBid.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  rw [ExecutionPayloadBid.dec_is_fixed_size, bind_ok, ite_eq_right (by decide)]
  -- The whole body is too deep for `simp` and `step` at the default recursion depth. The first
  -- 31 binds compute the length of the fixed part, 226, from constants: evaluate them one by one.
  refine WP.spec_bind (spec_of_eq (v := true) (by rfl)) ?_
  intro x0 hx0; subst hx0
  refine WP.spec_bind (spec_of_eq (v := 32#usize) (by rfl)) ?_
  intro x1 hx1; subst hx1
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 32#usize ?_)) ?_
  · rfl
  intro x2 hx2; subst hx2
  refine WP.spec_bind (spec_of_eq (v := 32#usize) (by rfl)) ?_
  intro x3 hx3; subst hx3
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 64#usize ?_)) ?_
  · rfl
  intro x4 hx4; subst hx4
  refine WP.spec_bind (spec_of_eq (v := 32#usize) (by rfl)) ?_
  intro x5 hx5; subst hx5
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 96#usize ?_)) ?_
  · rfl
  intro x6 hx6; subst hx6
  refine WP.spec_bind (spec_of_eq (v := 32#usize) (by rfl)) ?_
  intro x7 hx7; subst hx7
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 128#usize ?_)) ?_
  · rfl
  intro x8 hx8; subst hx8
  refine WP.spec_bind (spec_of_eq (v := true) (by rfl)) ?_
  intro x9 hx9; subst hx9
  refine WP.spec_bind (spec_of_eq (v := 20#usize) (by rfl)) ?_
  intro x10 hx10; subst hx10
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 148#usize ?_)) ?_
  · rfl
  intro x11 hx11; subst hx11
  refine WP.spec_bind (spec_of_eq (v := true) (by rfl)) ?_
  intro x12 hx12; subst hx12
  refine WP.spec_bind (spec_of_eq (v := 8#usize) (by rfl)) ?_
  intro x13 hx13; subst hx13
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 156#usize ?_)) ?_
  · rfl
  intro x14 hx14; subst hx14
  refine WP.spec_bind (spec_of_eq (v := 8#usize) (by rfl)) ?_
  intro x15 hx15; subst hx15
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 164#usize ?_)) ?_
  · rfl
  intro x16 hx16; subst hx16
  refine WP.spec_bind (spec_of_eq (v := 8#usize) (by rfl)) ?_
  intro x17 hx17; subst hx17
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 172#usize ?_)) ?_
  · rfl
  intro x18 hx18; subst hx18
  refine WP.spec_bind (spec_of_eq (v := 8#usize) (by rfl)) ?_
  intro x19 hx19; subst hx19
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 180#usize ?_)) ?_
  · rfl
  intro x20 hx20; subst hx20
  refine WP.spec_bind (spec_of_eq (v := 8#usize) (by rfl)) ?_
  intro x21 hx21; subst hx21
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 188#usize ?_)) ?_
  · rfl
  intro x22 hx22; subst hx22
  refine WP.spec_bind (spec_of_eq (v := false) (by rfl)) ?_
  intro x23 hx23; subst hx23
  refine WP.spec_bind (spec_of_eq (v := 4#usize) (by rfl)) ?_
  intro x24 hx24; subst hx24
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 192#usize ?_)) ?_
  · rfl
  intro x25 hx25; subst hx25
  refine WP.spec_bind (spec_of_eq (v := 32#usize) (by rfl)) ?_
  intro x26 hx26; subst hx26
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 224#usize ?_)) ?_
  · rfl
  intro x27 hx27; subst hx27
  refine WP.spec_bind (spec_of_eq (v := true) (by rfl)) ?_
  intro x28 hx28; subst hx28
  refine WP.spec_bind (spec_of_eq (v := 2#usize)
    (by rw [ite_eq_left rfl]; exact SszBitvector16.byte_len)) ?_
  intro x29 hx29; subst hx29
  refine WP.spec_bind (spec_of_eq (add_eq_ok _ _ 226#usize ?_)) ?_
  · rfl
  intro x30 hx30; subst hx30
  step with new.spec s 226#usize as ⟨ r0, hr0 ⟩
  have hsl : s.val.length = s.length := rfl
  have hl := Slice.len_val s
  rw [hsl]
  rcases r0 with cd | e0
  swap
  · -- the input is shorter than the fixed part
    obtain ⟨hlt, rfl⟩ := hr0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok, hlt, ↓reduceIte]
    refine ⟨?_, fun _ h => by cases h⟩
    simp only [Agrees]
    have := ErrMatch.fixedPart 226#usize s.len
    rw [hl] at this
    exact this
  obtain ⟨hF, hinv0⟩ := hr0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    show ¬ (s.length < 226) by omega, ↓reduceIte]
  -- fields 0 to 9: 32, 32, 32, 32 and 20 bytes, then five `u64`, which always decode
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize)
    (.byteVector 32) (fun a : Std.Array Std.U8 32#usize => .bytes (bytes a.val))
    32#usize rfl rfl (fun s' h => ArrayU8N.dec_ok 32#usize (by decide) s' h)
    cd s 226 0 [] 0 hinv0 (by scalar_tac) as ⟨ r1, d1, v0, hr1, hv0, hinv1 ⟩
  simp only [hr1, bind_ok]
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize)
    (.byteVector 32) (fun a : Std.Array Std.U8 32#usize => .bytes (bytes a.val))
    32#usize rfl rfl (fun s' h => ArrayU8N.dec_ok 32#usize (by decide) s' h)
    d1 s 226 32 [] 0 hinv1 (by scalar_tac) as ⟨ r2, d2, v1, hr2, hv1, hinv2 ⟩
  simp only [hr2, bind_ok]
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize)
    (.byteVector 32) (fun a : Std.Array Std.U8 32#usize => .bytes (bytes a.val))
    32#usize rfl rfl (fun s' h => ArrayU8N.dec_ok 32#usize (by decide) s' h)
    d2 s 226 64 [] 0 hinv2 (by scalar_tac) as ⟨ r3, d3, v2, hr3, hv2, hinv3 ⟩
  simp only [hr3, bind_ok]
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize)
    (.byteVector 32) (fun a : Std.Array Std.U8 32#usize => .bytes (bytes a.val))
    32#usize rfl rfl (fun s' h => ArrayU8N.dec_ok 32#usize (by decide) s' h)
    d3 s 226 96 [] 0 hinv3 (by scalar_tac) as ⟨ r4, d4, v3, hr4, hv3, hinv4 ⟩
  simp only [hr4, bind_ok]
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 20#usize)
    (.byteVector 20) (fun a : Std.Array Std.U8 20#usize => .bytes (bytes a.val))
    20#usize rfl rfl (fun s' h => ArrayU8N.dec_ok 20#usize (by decide) s' h)
    d4 s 226 128 [] 0 hinv4 (by scalar_tac) as ⟨ r5, d5, v4, hr5, hv4, hinv5 ⟩
  simp only [hr5, bind_ok]
  step with fixed_part_ok (libssz_codec.U64.Insts.LibsszDecodeSszDecode)
    (Desc.uint64) (fun x : Std.U64 => .uint x.val)
    8#usize rfl rfl (fun s' h => U64.dec_ok s' h)
    d5 s 226 148 [] 0 hinv5 (by scalar_tac) as ⟨ r6, d6, v5, hr6, hv5, hinv6 ⟩
  simp only [hr6, bind_ok]
  step with fixed_part_ok (libssz_codec.U64.Insts.LibsszDecodeSszDecode)
    (Desc.uint64) (fun x : Std.U64 => .uint x.val)
    8#usize rfl rfl (fun s' h => U64.dec_ok s' h)
    d6 s 226 156 [] 0 hinv6 (by scalar_tac) as ⟨ r7, d7, v6, hr7, hv6, hinv7 ⟩
  simp only [hr7, bind_ok]
  step with fixed_part_ok (libssz_codec.U64.Insts.LibsszDecodeSszDecode)
    (Desc.uint64) (fun x : Std.U64 => .uint x.val)
    8#usize rfl rfl (fun s' h => U64.dec_ok s' h)
    d7 s 226 164 [] 0 hinv7 (by scalar_tac) as ⟨ r8, d8, v7, hr8, hv7, hinv8 ⟩
  simp only [hr8, bind_ok]
  step with fixed_part_ok (libssz_codec.U64.Insts.LibsszDecodeSszDecode)
    (Desc.uint64) (fun x : Std.U64 => .uint x.val)
    8#usize rfl rfl (fun s' h => U64.dec_ok s' h)
    d8 s 226 172 [] 0 hinv8 (by scalar_tac) as ⟨ r9, d9, v8, hr9, hv8, hinv9 ⟩
  simp only [hr9, bind_ok]
  step with fixed_part_ok (libssz_codec.U64.Insts.LibsszDecodeSszDecode)
    (Desc.uint64) (fun x : Std.U64 => .uint x.val)
    8#usize rfl rfl (fun s' h => U64.dec_ok s' h)
    d9 s 226 180 [] 0 hinv9 (by scalar_tac) as ⟨ r10, d10, v9, hr10, hv9, hinv10 ⟩
  simp only [hr10, bind_ok]
  -- field 10, `blob_kzg_commitments`: the only offset
  step with decode_fixed_part.first_spec
    (libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode
      (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 48#usize)) rfl
    d10 s 226 188 0 hinv10 (by omega) (by omega) as ⟨ r11, d11, hr11 ⟩
  have hfp10 : d10.fixed_part_len.val = 226 := hinv10.2.1
  rcases r11 with o11 | e11
  swap
  · obtain ⟨hne, g, hg, rfl⟩ := hr11
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    refine ⟨?_, fun _ h => by cases h⟩
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, Agrees]
    have := ErrMatch.firstOffsetAt d10.fixed_part_len g
    rw [hfp10, hg] at this
    exact this
  obtain ⟨rfl, ho1, hinv11⟩ := hr11
  simp only [bind_ok]
  -- field 11, `execution_requests_root`: always decodes
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize)
    (.byteVector 32) (fun a : Std.Array Std.U8 32#usize => .bytes (bytes a.val))
    32#usize rfl rfl (fun s' h => ArrayU8N.dec_ok 32#usize (by decide) s' h)
    d11 s 226 192 [226] 0 hinv11 (by scalar_tac) as ⟨ r12, d12, v11, hr12, hv11, hinv12 ⟩
  simp only [hr12, bind_ok]
  -- field 12, `inclusion_list_bits`: 2 bytes with no padding bits, which always decode, to
  -- canonical bytes
  step with fixed_part_ok_with
    (libssz_types.bitvector.SszBitvector.Insts.LibsszDecodeSszDecode 16#usize)
    (.bitVector 16) (fun v : libssz_types.bitvector.SszBitvector 16#usize => bvV v)
    (fun v => Canon (bytes v.bytes.val) 16)
    2#usize rfl SszBitvector16.byte_len (fun s' h => SszBitvector16.dec_ok s' h)
    d12 s 226 224 [226] 0 hinv12 (by scalar_tac) as ⟨ r13, d13, v12, hr13, hv12, hc12, hinv13 ⟩
  simp only [hr13, bind_ok]
  -- the fixed fields on EthLib's side, and the offset
  simp only [ho1, ne_eq, not_true_eq_false, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7,
    hv8, hv9, hv11, hv12, ex_ok_bind]
  -- the variable-part pass: the fixed fields are already decoded
  step with decode_variable_part.fixed_spec
    (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize) rfl _ v0 as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize) rfl _ v1 as ⟨ q, dq, hq, hdq ⟩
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
    (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 20#usize) rfl _ v4 as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    libssz_codec.U64.Insts.LibsszDecodeSszDecode rfl _ v5 as ⟨ q, dq, hq, hdq ⟩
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
  -- `blob_kzg_commitments`: the body from the offset to the end
  step with decode_variable_part.var_spec
    (libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode
      (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 48#usize))
    (.progressiveList (.byteVector 48) none)
    (fun l : libssz_types.progressive_list.ProgressiveList (Std.Array Std.U8 48#usize) =>
      .seq (l.val.map fun a => .bytes (bytes a.val))) rfl
    (fun s' hs' => ProgressiveListU8M.from_ssz_bytes.spec 48#usize (by decide) s' hs') _ none s
    226 _ [226] 0 hinv13 hs (by simp) s.length (by simp) (by simp; omega) (le_refl _)
    as ⟨ q, dq, hq, hinvq ⟩
  simp only [List.getElem_cons_zero] at hq
  rcases q with w10 | e
  swap
  · obtain ⟨e', he', hm⟩ := Agrees.err_eq hq
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    refine ⟨?_, fun _ h => by cases h⟩
    simp only [he', ex_error_bind, Agrees]
    exact hm
  simp only [Agrees.ok_eq hq, ex_ok_bind, bind_ok]
  clear hq
  -- the last two fixed fields
  step with decode_variable_part.fixed_spec
    (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize) rfl _ v11 as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    (libssz_types.bitvector.SszBitvector.Insts.LibsszDecodeSszDecode 16#usize) rfl _ v12
    as ⟨ q, dq, hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok, WP.spec_ok]
  refine ⟨by simp only [Agrees, Except.pure, epbV], ?_⟩
  rintro x ⟨⟩
  exact hc12

end Libssz.SszTypes
