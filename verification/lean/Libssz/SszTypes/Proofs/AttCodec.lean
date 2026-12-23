module
public import Libssz.SszTypes.Proofs.PayloadCodec
public import Libssz.SszTypes.Proofs.Blocks

@[expose] public section

/-!
# The encode of the attestation and deposit containers

The containers of this file derive `SszEncode`, and `ssz_append` writes what EthLib's
`serialize` gives.

* `IndexedAttestation`, `Attestation`, `PendingAttestation` and `AttesterSlashing` hold a list or
  a bitlist, so `ssz_append` writes their fixed part with `ContainerEncoder`.
* `DepositData` and `Deposit` are fixed-size, so `ssz_append` writes them in place.

`AttestationData` comes from the tree extraction, whose encode is the codec one, field by field.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Ssz
open Libssz.Proofs
namespace Libssz.SszTypes

/-! ## `AttestationData` of the tree extraction -/

/-- A `Checkpoint` of the tree extraction, as one of the codec extraction. -/
def cpC (c : libssz_merkle.verif_example.Checkpoint) : libssz_codec.verif_example.Checkpoint :=
  ⟨c.epoch, c.root⟩

/-- An `AttestationData` of the tree extraction, as one of the codec extraction. -/
def adC (x : libssz_merkle.verif_example.AttestationData) :
    libssz_codec.verif_example.AttestationData :=
  ⟨x.slot, x.index, x.beacon_block_root, cpC x.source, cpC x.target⟩

/-- The EthLib value of a tree `AttestationData` is that of its codec copy. -/
theorem adV_eq (x : libssz_merkle.verif_example.AttestationData) :
    Libssz.Merkle.adV x = adToV (adC x) := rfl

/-- `ssz_write_fixed` of a tree `Checkpoint` is that of its codec copy. -/
theorem mCheckpoint.write_fixed_eq (c : libssz_merkle.verif_example.Checkpoint)
    (out : Slice Std.U8) :
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode.ssz_write_fixed c out =
    libssz_codec.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode.ssz_write_fixed (cpC c)
      out := by
  rw [libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode.ssz_write_fixed,
    libssz_codec.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode.ssz_write_fixed]
  have hm : libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      libssz_codec.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed := rfl
  simp only [hm, Checkpoint.has_write_fixed, bind_ok, ↓reduceIte]
  rfl

/-- A tree `AttestationData` is written in place. -/
theorem mAD.has_write_fixed :
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      ok true :=
  AttestationData.has_write_fixed

/-- A tree `AttestationData` is fixed-size. -/
theorem mAD.is_fixed_size :
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode.is_fixed_size =
      ok true :=
  AttestationData.enc_is_fixed_size

/-- A tree `AttestationData` takes 128 bytes. -/
theorem mAD.fixed_size :
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode.fixed_size =
      ok 128#usize :=
  AttestationData.enc_fixed_size

private theorem mAD.write_fixed_eq (x : libssz_merkle.verif_example.AttestationData)
    (out : Slice Std.U8) :
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out =
    libssz_codec.verif_example.AttestationData.Insts.LibsszEncodeSszEncode.ssz_write_fixed (adC x)
      out := by
  rw [libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode.ssz_write_fixed,
    libssz_codec.verif_example.AttestationData.Insts.LibsszEncodeSszEncode.ssz_write_fixed]
  simp only [mAD.has_write_fixed, AttestationData.has_write_fixed, bind_ok, ↓reduceIte,
    mCheckpoint.write_fixed_eq]
  rfl

/-- `ssz_write_fixed` of the tree's `AttestationData` writes its 128 bytes. -/
theorem mAD.ssz_write_fixed.bytes_spec (x : libssz_merkle.verif_example.AttestationData)
    (out : Slice Std.U8) (h : out.length = 128) :
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out
      ⦃ out' => bytes out'.val = adEnc (adC x) ⦄ := by
  rw [mAD.write_fixed_eq]
  exact AttestationData.ssz_write_fixed.bytes_spec (adC x) out h



/-! ## Lists of `u64` -/

/-- Each `u64` of a run takes 8 bytes. -/
theorem concatParts_u64_size (l : List Std.U64) :
    (concatParts (l.map fun x => uintBytes 8 x.val)).size = 8 * l.length := by
  rw [concatParts_size 8 _ (by
    simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact uintBytes_size _ _)]
  simp [Nat.mul_comm]

/-- `SszList<u64, N>::ssz_append` appends the 8 bytes of each item. -/
theorem SszListU64.bytes_spec {N : Std.Usize} (l : libssz_types.list.SszList Std.U64 N)
    (b : alloc.vec.Vec Std.U8)
    (h : b.length + (concatParts (l.val.map fun x => uintBytes 8 x.val)).size ≤ Usize.max) :
    (libssz_types.list.SszList.Insts.LibsszEncodeSszEncode N
      libssz_types.U64.Insts.LibsszEncodeSszEncode).ssz_append l b ⦃ b' =>
      bytes b'.val = bytes b.val ++ concatParts (l.val.map fun x => uintBytes 8 x.val) ⦄ := by
  rw [concatParts_u64_size] at h
  show libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append _ l b ⦃ _ ⦄
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
    libssz_types.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.ssz_append
    libssz_codec.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.ssz_append
  have h1 : libssz_types.U64.Insts.LibsszEncodeSszEncode.is_fixed_size = ok true := rfl
  simp only [h1, bind_ok, ↓reduceIte]
  have hd : (alloc.vec.Vec.deref l).val = l.val := by simp [alloc.vec.Vec.deref]
  have := U64.append_fixed_slice.spec (alloc.vec.Vec.deref l) b
    (by simpa [alloc.vec.Vec.deref] using h)
  rw [hd] at this
  exact this

/-- `SszList<u64, N>::encoded_len` is 8 bytes per item. -/
theorem SszListU64.encoded_len {N : Std.Usize} (l : libssz_types.list.SszList Std.U64 N)
    (h : 8 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.encoded_len
      libssz_types.U64.Insts.LibsszEncodeSszEncode l ⦃ n => n.val = 8 * l.length ⦄ := by
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.encoded_len
    libssz_types.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.encoded_len
    libssz_codec.alloc.vec.Vec.Insts.LibsszEncodeSszEncode.encoded_len
  have h1 : libssz_types.U64.Insts.LibsszEncodeSszEncode.fixed_size = ok 8#usize := rfl
  have h2 : libssz_types.U64.Insts.LibsszEncodeSszEncode.is_fixed_size = ok true := rfl
  simp only [h1, h2, bind_ok, ↓reduceIte]
  step as ⟨ n, hn ⟩
  scalar_tac

/-! ## `IndexedAttestation` -/

/-- What libssz writes for an `IndexedAttestation`: the 228-byte fixed part (the offset of
`attesting_indices`, `data` and `signature`), then the 8 bytes of each index. -/
def iaEnc (x : libssz_types.verif_example.IndexedAttestation) : Bytes :=
  uintBytes 4 228 ++ adEnc (adC x.data) ++ bytes x.signature.val ++
    concatParts (x.attesting_indices.val.map fun i => uintBytes 8 i.val)

/-- An `IndexedAttestation` takes 228 bytes and 8 per index. -/
theorem iaEnc_size (x : libssz_types.verif_example.IndexedAttestation) :
    (iaEnc x).size = 228 + 8 * x.attesting_indices.length := by
  simp only [iaEnc, Array.size_append, uintBytes_size, adEnc_size, bytes_size,
    concatParts_u64_size]
  simp [alloc.vec.Vec.length]

private theorem IA.encoded_len.spec (x : libssz_types.verif_example.IndexedAttestation)
    (h : 228 + 8 * x.attesting_indices.length ≤ Usize.max) :
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode.encoded_len x
      ⦃ n => n.val = 228 + 8 * x.attesting_indices.length ⦄ := by
  unfold libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode.encoded_len
  simp only [libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.is_fixed_size,
    mAD.is_fixed_size, mAD.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    bind_ok, ↓reduceIte, Bool.false_eq_true]
  step with SszListU64.encoded_len x.attesting_indices (by omega) as ⟨ e1, he1 ⟩
  step*

/-- **`IndexedAttestation::ssz_append`** appends `iaEnc x`. -/
theorem IndexedAttestation.ssz_append.bytes_spec
    (x : libssz_types.verif_example.IndexedAttestation) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + (iaEnc x).size ≤ Usize.max) :
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => bytes buf'.val = bytes buf.val ++ iaEnc x ⦄ := by
  have hsize := iaEnc_size x
  unfold libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode.ssz_append
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode.is_fixed_size
  simp only [libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_types.libssz.encode.SszEncode.ssz_has_write_fixed.default,
    libssz_codec.encode.SszEncode.ssz_has_write_fixed.default,
    mAD.is_fixed_size, mAD.fixed_size, mAD.has_write_fixed,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    bind_ok, ↓reduceIte, Bool.false_eq_true]
  simp only [libssz_types.libssz.encode.ContainerEncoder.with_capacity,
    libssz.encode.ContainerEncoder.with_capacity,
    libssz_types.libssz.encode.ContainerEncoder.append_fixed,
    libssz.encode.ContainerEncoder.append_fixed,
    libssz_types.libssz.encode.ContainerEncoder.append_variable,
    libssz.encode.ContainerEncoder.append_variable,
    libssz_types.libssz.encode.ContainerEncoder.finalize,
    libssz.encode.ContainerEncoder.finalize]
  step*
  step with IA.encoded_len.spec x (by omega) as ⟨ tot ⟩
  step with with_capacity.spec buf fixed_part_len tot (by scalar_tac)
    as ⟨ e0, back0, hinv0, hback0 ⟩
  rw [show fixed_part_len.val = 228 by scalar_tac] at hinv0
  step with append_variable.spec _
    (fun l : libssz_types.list.SszList Std.U64 2048#usize =>
      concatParts (l.val.map fun i : Std.U64 => uintBytes 8 i.val))
    (SszListU64.bytes_spec (N := 2048#usize)) _
    x.attesting_indices _ 228 _ _ hinv0 (by simp)
    (by rw [hinv0.length]; simp [concatParts_u64_size] at h hsize ⊢; omega)
    as ⟨ e1, bk1, hinv1, hbk1 ⟩
  step with append_fixed.spec_write
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode
    (fun a => adEnc (adC a)) 128#usize mAD.fixed_size
    mAD.has_write_fixed _ x.data _ 228 _ _ (adEnc_size _)
    (fun out ho => mAD.ssz_write_fixed.bytes_spec x.data out ho) hinv1
    (by simp [uintBytes_size, adEnc_size]) as ⟨ e2, bk2, hinv2, hbk2 ⟩
  step with ArrayU8N.append_fixed 96#usize (by decide) _ x.signature _ 228 _ _ hinv2
    (by simp [uintBytes_size, adEnc_size]) as ⟨ e3, bk3, hinv3, hbk3 ⟩
  step with finalize.spec _ _ 228 _ _ hinv3 (by simp [uintBytes_size, adEnc_size])
    as ⟨ ce, hce ⟩
  simp only [hback0, hbk1, hbk2, hbk3]
  apply Array.toList_inj.mp
  simp only [bytes, Array.toList_append, hce, iaEnc, List.toList_toArray]
  simp


/-- What EthLib gives for an `IndexedAttestation` with at most 2048 indices: `iaEnc x`. -/
theorem IndexedAttestation.ethlib_encode (x : libssz_types.verif_example.IndexedAttestation)
    (hai : x.attesting_indices.length ≤ 2048) :
    serialize (.container iaNames iaFields) (iaV x) = .ok (iaEnc x) := by
  have hsize := iaEnc_size x
  have hlS := U64.serialize_list x.attesting_indices.val 2048 hai (by
    simp only [alloc.vec.Vec.length] at hai; omega)
  rw [iaV, serialize]
  simp only [serializeStruct, iaFields, uintSeqV]
  rw [serializeFields_cons, hlS, ex_ok_bind, serializeFields_cons, adV_eq,
    AttestationData.ethlib_encode, ex_ok_bind, serializeFields_cons,
    ArrayU8N.ser' 96 96#usize rfl (by decide) x.signature, ex_ok_bind, serializeFields_nil]
  simp only [pure, Except.pure, ex_ok_bind]
  have hf : [Desc.list Desc.uint64 2048, Desc.container adNames adFields, Desc.byteVector 96].map
      Desc.isFixed = [false, true, true] := by decide
  rw [hf, assemble]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, headWidth, headWidthFrom, bodyWidth,
    bodyWidthFrom, headOf, headOfFrom, bodiesOf, bodiesOfFrom, ↓reduceIte, bytesPerOffset,
    Bool.false_eq_true, bytes_size, adEnc_size]
  split
  · rename_i hc
    exfalso
    simp [concatParts_u64_size] at hc
    simp only [alloc.vec.Vec.length] at hai
    omega
  · simp [iaEnc, pure, Except.pure]

/-- **`IndexedAttestation` encode ≡ EthLib**, for at most 2048 indices. -/
theorem IndexedAttestation.encode.agrees (x : libssz_types.verif_example.IndexedAttestation)
    (hai : x.attesting_indices.length ≤ 2048) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + (228 + 8 * x.attesting_indices.length) ≤ Usize.max) :
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container iaNames iaFields) (iaV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  apply WP.spec_mono (IndexedAttestation.ssz_append.bytes_spec x buf
    (by rw [iaEnc_size]; exact h))
  intro buf' hb'
  exact ⟨_, IndexedAttestation.ethlib_encode x hai, hb'⟩


/-! ## Bitlists -/

/-- What libssz writes for a bitlist: its bits and the delimiter. -/
def blEnc {N : Std.Usize} (x : libssz_types.bitlist.SszBitlist N) : Bytes :=
  packBitsDelimited (unpackBits (bytes x.bytes.val) x.len.val)

/-- A bitlist takes one byte per 8 bits, and one more for the delimiter. -/
theorem blEnc_size {N : Std.Usize} (x : libssz_types.bitlist.SszBitlist N) :
    (blEnc x).size = x.len.val / 8 + 1 := by
  simp only [blEnc, packBitsDelimited, packBits, Array.size_ofFn, unpackBits_size]
  omega

/-- `SszBitlist<N>::ssz_append` appends `blEnc x`, if the bytes are canonical and there are at
most `N` bits. -/
theorem SszBitlist.bytes_spec {N : Std.Usize} (x : libssz_types.bitlist.SszBitlist N)
    (hc : Canon (bytes x.bytes.val) x.len.val) (hlen : x.len.val ≤ N.val)
    (b : alloc.vec.Vec Std.U8) (h : b.length + (blEnc x).size ≤ Usize.max) :
    (libssz_types.bitlist.SszBitlist.Insts.LibsszEncodeSszEncode N).ssz_append x b ⦃ b' =>
      bytes b'.val = bytes b.val ++ blEnc x ⦄ := by
  rw [blEnc_size] at h
  apply WP.spec_mono (SszBitlist.ssz_append.spec x b hc hlen h)
  rintro b' ⟨enc, henc, hb'⟩
  have hser : serialize (.bitList N.val) (.bits (unpackBits (bytes x.bytes.val) x.len.val)) =
      .ok (blEnc x) := by
    simp [serialize, hlen, blEnc]
  rw [hser] at henc
  cases henc
  exact hb'


/-! ## `Attestation` -/

/-- What libssz writes for an `Attestation`: the 228-byte fixed part (the offset of
`aggregation_bits`, `data` and `signature`), then the bits and their delimiter. -/
def attEnc (x : libssz_types.verif_example.Attestation) : Bytes :=
  uintBytes 4 228 ++ adEnc (adC x.data) ++ bytes x.signature.val ++ blEnc x.aggregation_bits

/-- An `Attestation` takes 228 bytes and its bitlist. -/
theorem attEnc_size (x : libssz_types.verif_example.Attestation) :
    (attEnc x).size = 228 + (x.aggregation_bits.len.val / 8 + 1) := by
  simp only [attEnc, Array.size_append, uintBytes_size, adEnc_size, bytes_size, blEnc_size]
  simp

private theorem Att.encoded_len.spec (x : libssz_types.verif_example.Attestation)
    (h : 228 + (x.aggregation_bits.len.val / 8 + 1) ≤ Usize.max) :
    libssz_types.verif_example.Attestation.Insts.LibsszEncodeSszEncode.encoded_len x
      ⦃ _ => True ⦄ := by
  unfold libssz_types.verif_example.Attestation.Insts.LibsszEncodeSszEncode.encoded_len
    libssz_types.bitlist.SszBitlist.Insts.LibsszEncodeSszEncode.encoded_len
  simp only [libssz_types.bitlist.SszBitlist.Insts.LibsszEncodeSszEncode.is_fixed_size,
    mAD.is_fixed_size, mAD.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    bind_ok, ↓reduceIte, Bool.false_eq_true]
  step*

/-- **`Attestation::ssz_append`** appends `attEnc x`, if the bits are canonical and at most
2048. -/
theorem Attestation.ssz_append.bytes_spec (x : libssz_types.verif_example.Attestation)
    (hc : Canon (bytes x.aggregation_bits.bytes.val) x.aggregation_bits.len.val)
    (hlen : x.aggregation_bits.len.val ≤ 2048) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + (attEnc x).size ≤ Usize.max) :
    libssz_types.verif_example.Attestation.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => bytes buf'.val = bytes buf.val ++ attEnc x ⦄ := by
  have hsize := attEnc_size x
  unfold libssz_types.verif_example.Attestation.Insts.LibsszEncodeSszEncode.ssz_append
    libssz_types.verif_example.Attestation.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed
    libssz_types.verif_example.Attestation.Insts.LibsszEncodeSszEncode.is_fixed_size
  simp only [libssz_types.bitlist.SszBitlist.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_types.libssz.encode.SszEncode.ssz_has_write_fixed.default,
    libssz_codec.encode.SszEncode.ssz_has_write_fixed.default,
    mAD.is_fixed_size, mAD.fixed_size, mAD.has_write_fixed,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    bind_ok, ↓reduceIte, Bool.false_eq_true]
  simp only [libssz_types.libssz.encode.ContainerEncoder.with_capacity,
    libssz.encode.ContainerEncoder.with_capacity,
    libssz_types.libssz.encode.ContainerEncoder.append_fixed,
    libssz.encode.ContainerEncoder.append_fixed,
    libssz_types.libssz.encode.ContainerEncoder.append_variable,
    libssz.encode.ContainerEncoder.append_variable,
    libssz_types.libssz.encode.ContainerEncoder.finalize,
    libssz.encode.ContainerEncoder.finalize]
  step*
  step with Att.encoded_len.spec x (by omega) as ⟨ tot ⟩
  step with with_capacity.spec buf fixed_part_len tot (by scalar_tac)
    as ⟨ e0, back0, hinv0, hback0 ⟩
  rw [show fixed_part_len.val = 228 by scalar_tac] at hinv0
  step with append_variable.spec_at _ blEnc x.aggregation_bits
    (SszBitlist.bytes_spec x.aggregation_bits hc hlen) _ _ 228 _ _ hinv0 (by simp)
    (by rw [hinv0.length, blEnc_size]; simp at h hsize ⊢; omega)
    as ⟨ e1, bk1, hinv1, hbk1 ⟩
  step with append_fixed.spec_write
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode
    (fun a => adEnc (adC a)) 128#usize mAD.fixed_size
    mAD.has_write_fixed _ x.data _ 228 _ _ (adEnc_size _)
    (fun out ho => mAD.ssz_write_fixed.bytes_spec x.data out ho) hinv1
    (by simp [uintBytes_size, adEnc_size]) as ⟨ e2, bk2, hinv2, hbk2 ⟩
  step with ArrayU8N.append_fixed 96#usize (by decide) _ x.signature _ 228 _ _ hinv2
    (by simp [uintBytes_size, adEnc_size]) as ⟨ e3, bk3, hinv3, hbk3 ⟩
  step with finalize.spec _ _ 228 _ _ hinv3 (by simp [uintBytes_size, adEnc_size])
    as ⟨ ce, hce ⟩
  simp only [hback0, hbk1, hbk2, hbk3]
  apply Array.toList_inj.mp
  simp only [bytes, Array.toList_append, hce, attEnc, List.toList_toArray]
  simp

/-- What EthLib gives for an `Attestation` with at most 2048 bits: `attEnc x`. -/
theorem Attestation.ethlib_encode (x : libssz_types.verif_example.Attestation)
    (hlen : x.aggregation_bits.len.val ≤ 2048) :
    serialize (.container attNames attFields) (attV x) = .ok (attEnc x) := by
  have hsize := attEnc_size x
  have hbS : serialize (.bitList 2048) (blV x.aggregation_bits) =
      .ok (blEnc x.aggregation_bits) := by
    simp [serialize, blV, blEnc, hlen]
  rw [attV, serialize]
  simp only [serializeStruct, attFields]
  rw [serializeFields_cons, hbS, ex_ok_bind, serializeFields_cons, adV_eq,
    AttestationData.ethlib_encode, ex_ok_bind, serializeFields_cons,
    ArrayU8N.ser' 96 96#usize rfl (by decide) x.signature, ex_ok_bind, serializeFields_nil]
  simp only [pure, Except.pure, ex_ok_bind]
  have hf : [Desc.bitList 2048, Desc.container adNames adFields, Desc.byteVector 96].map
      Desc.isFixed = [false, true, true] := by decide
  rw [hf, assemble]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, headWidth, headWidthFrom, bodyWidth,
    bodyWidthFrom, headOf, headOfFrom, bodiesOf, bodiesOfFrom, ↓reduceIte, bytesPerOffset,
    Bool.false_eq_true, bytes_size, adEnc_size]
  split
  · rename_i hc
    exfalso
    simp [blEnc_size] at hc
    omega
  · simp [attEnc, pure, Except.pure]

/-- **`Attestation` encode ≡ EthLib**, for at most 2048 canonical bits. -/
theorem Attestation.encode.agrees (x : libssz_types.verif_example.Attestation)
    (hc : Canon (bytes x.aggregation_bits.bytes.val) x.aggregation_bits.len.val)
    (hlen : x.aggregation_bits.len.val ≤ 2048) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + (228 + (x.aggregation_bits.len.val / 8 + 1)) ≤ Usize.max) :
    libssz_types.verif_example.Attestation.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container attNames attFields) (attV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  apply WP.spec_mono (Attestation.ssz_append.bytes_spec x hc hlen buf
    (by rw [attEnc_size]; exact h))
  intro buf' hb'
  exact ⟨_, Attestation.ethlib_encode x hlen, hb'⟩

/-! ## `PendingAttestation` -/

/-- What libssz writes for a `PendingAttestation`: the 148-byte fixed part, then the bits. -/
def paEnc (x : libssz_types.verif_example.PendingAttestation) : Bytes :=
  uintBytes 4 148 ++ adEnc (adC x.data) ++ uintBytes 8 x.inclusion_delay.val ++
    uintBytes 8 x.proposer_index.val ++ blEnc x.aggregation_bits

/-- A `PendingAttestation` takes 148 bytes and its bitlist. -/
theorem paEnc_size (x : libssz_types.verif_example.PendingAttestation) :
    (paEnc x).size = 148 + (x.aggregation_bits.len.val / 8 + 1) := by
  simp only [paEnc, Array.size_append, uintBytes_size, adEnc_size, blEnc_size]

private theorem PA.encoded_len.spec (x : libssz_types.verif_example.PendingAttestation)
    (h : 148 + (x.aggregation_bits.len.val / 8 + 1) ≤ Usize.max) :
    libssz_types.verif_example.PendingAttestation.Insts.LibsszEncodeSszEncode.encoded_len x
      ⦃ _ => True ⦄ := by
  unfold libssz_types.verif_example.PendingAttestation.Insts.LibsszEncodeSszEncode.encoded_len
    libssz_types.bitlist.SszBitlist.Insts.LibsszEncodeSszEncode.encoded_len
  simp only [libssz_types.bitlist.SszBitlist.Insts.LibsszEncodeSszEncode.is_fixed_size,
    mAD.is_fixed_size, mAD.fixed_size,
    libssz_types.U64.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_types.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    U64.Insts.LibsszEncodeSszEncode.is_fixed_size, U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    bind_ok, ↓reduceIte, Bool.false_eq_true]
  step*

/-- **`PendingAttestation::ssz_append`** appends `paEnc x`, if the bits are canonical and at most
2048. -/
theorem PendingAttestation.ssz_append.bytes_spec
    (x : libssz_types.verif_example.PendingAttestation)
    (hc : Canon (bytes x.aggregation_bits.bytes.val) x.aggregation_bits.len.val)
    (hlen : x.aggregation_bits.len.val ≤ 2048) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + (paEnc x).size ≤ Usize.max) :
    libssz_types.verif_example.PendingAttestation.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => bytes buf'.val = bytes buf.val ++ paEnc x ⦄ := by
  have hsize := paEnc_size x
  unfold libssz_types.verif_example.PendingAttestation.Insts.LibsszEncodeSszEncode.ssz_append
    libssz_types.verif_example.PendingAttestation.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed
    libssz_types.verif_example.PendingAttestation.Insts.LibsszEncodeSszEncode.is_fixed_size
  simp only [libssz_types.bitlist.SszBitlist.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_types.libssz.encode.SszEncode.ssz_has_write_fixed.default,
    libssz_codec.encode.SszEncode.ssz_has_write_fixed.default,
    mAD.is_fixed_size, mAD.fixed_size, mAD.has_write_fixed,
    libssz_types.U64.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_types.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    U64.Insts.LibsszEncodeSszEncode.is_fixed_size, U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    bind_ok, ↓reduceIte, Bool.false_eq_true]
  simp only [libssz_types.libssz.encode.ContainerEncoder.with_capacity,
    libssz.encode.ContainerEncoder.with_capacity,
    libssz_types.libssz.encode.ContainerEncoder.append_fixed,
    libssz.encode.ContainerEncoder.append_fixed,
    libssz_types.libssz.encode.ContainerEncoder.append_variable,
    libssz.encode.ContainerEncoder.append_variable,
    libssz_types.libssz.encode.ContainerEncoder.finalize,
    libssz.encode.ContainerEncoder.finalize]
  step*
  step with PA.encoded_len.spec x (by omega) as ⟨ tot ⟩
  step with with_capacity.spec buf fixed_part_len tot (by scalar_tac)
    as ⟨ e0, back0, hinv0, hback0 ⟩
  rw [show fixed_part_len.val = 148 by scalar_tac] at hinv0
  step with append_variable.spec_at _ blEnc x.aggregation_bits
    (SszBitlist.bytes_spec x.aggregation_bits hc hlen) _ _ 148 _ _ hinv0 (by simp)
    (by rw [hinv0.length, blEnc_size]; simp at h hsize ⊢; omega)
    as ⟨ e1, bk1, hinv1, hbk1 ⟩
  step with append_fixed.spec_write
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode
    (fun a => adEnc (adC a)) 128#usize mAD.fixed_size
    mAD.has_write_fixed _ x.data _ 148 _ _ (adEnc_size _)
    (fun out ho => mAD.ssz_write_fixed.bytes_spec x.data out ho) hinv1
    (by simp [uintBytes_size, adEnc_size]) as ⟨ e2, bk2, hinv2, hbk2 ⟩
  step with U64.append_fixed _ x.inclusion_delay _ 148 _ _ hinv2
    (by simp [uintBytes_size, adEnc_size]) as ⟨ e3, bk3, hinv3, hbk3 ⟩
  step with U64.append_fixed _ x.proposer_index _ 148 _ _ hinv3
    (by simp [uintBytes_size, adEnc_size]) as ⟨ e4, bk4, hinv4, hbk4 ⟩
  step with finalize.spec _ _ 148 _ _ hinv4 (by simp [uintBytes_size, adEnc_size])
    as ⟨ ce, hce ⟩
  simp only [hback0, hbk1, hbk2, hbk3, hbk4]
  apply Array.toList_inj.mp
  simp only [bytes, Array.toList_append, hce, paEnc, List.toList_toArray]
  simp

/-- What EthLib gives for a `PendingAttestation` with at most 2048 bits: `paEnc x`. -/
theorem PendingAttestation.ethlib_encode (x : libssz_types.verif_example.PendingAttestation)
    (hlen : x.aggregation_bits.len.val ≤ 2048) :
    serialize (.container paNames paFields) (paV x) = .ok (paEnc x) := by
  have hsize := paEnc_size x
  have hbS : serialize (.bitList 2048) (blV x.aggregation_bits) =
      .ok (blEnc x.aggregation_bits) := by
    simp [serialize, blV, blEnc, hlen]
  rw [paV, serialize]
  simp only [serializeStruct, paFields]
  rw [serializeFields_cons, hbS, ex_ok_bind, serializeFields_cons, adV_eq,
    AttestationData.ethlib_encode, ex_ok_bind, serializeFields_cons,
    U64.ser x.inclusion_delay, ex_ok_bind, serializeFields_cons,
    U64.ser x.proposer_index, ex_ok_bind, serializeFields_nil]
  simp only [pure, Except.pure, ex_ok_bind]
  have hf : [Desc.bitList 2048, Desc.container adNames adFields, Desc.uint64, Desc.uint64].map
      Desc.isFixed = [false, true, true, true] := by decide
  rw [hf, assemble]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, headWidth, headWidthFrom, bodyWidth,
    bodyWidthFrom, headOf, headOfFrom, bodiesOf, bodiesOfFrom, ↓reduceIte, bytesPerOffset,
    Bool.false_eq_true, adEnc_size, uintBytes_size]
  split
  · rename_i hc
    exfalso
    simp [blEnc_size] at hc
    omega
  · simp [paEnc, pure, Except.pure]

/-- **`PendingAttestation` encode ≡ EthLib**, for at most 2048 canonical bits. -/
theorem PendingAttestation.encode.agrees (x : libssz_types.verif_example.PendingAttestation)
    (hc : Canon (bytes x.aggregation_bits.bytes.val) x.aggregation_bits.len.val)
    (hlen : x.aggregation_bits.len.val ≤ 2048) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + (148 + (x.aggregation_bits.len.val / 8 + 1)) ≤ Usize.max) :
    libssz_types.verif_example.PendingAttestation.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container paNames paFields) (paV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  apply WP.spec_mono (PendingAttestation.ssz_append.bytes_spec x hc hlen buf
    (by rw [paEnc_size]; exact h))
  intro buf' hb'
  exact ⟨_, PendingAttestation.ethlib_encode x hlen, hb'⟩

/-! ## `DepositData` -/

/-- What libssz writes for a `DepositData`: its four fields, 184 bytes. -/
def ddEnc (x : libssz_types.verif_example.DepositData) : Bytes :=
  bytes x.pubkey.val ++ bytes x.withdrawal_credentials.val ++ uintBytes 8 x.amount.val ++
    bytes x.signature.val

/-- A `DepositData` takes 184 bytes. -/
theorem ddEnc_size (x : libssz_types.verif_example.DepositData) : (ddEnc x).size = 184 := by
  simp [ddEnc, uintBytes_size]

/-- EthLib encodes a `DepositData` as `ddEnc`. -/
theorem DepositData.ethlib_encode (x : libssz_types.verif_example.DepositData) :
    serialize (.container ddNames ddFields) (ddV x) = .ok (ddEnc x) := by
  have hc : ddEnc x = concatParts [bytes x.pubkey.val, bytes x.withdrawal_credentials.val,
      uintBytes 8 x.amount.val, bytes x.signature.val] := by
    simp [ddEnc, concatParts, Array.append_assoc]
  rw [ddV, ddFields, hc]
  apply eth_encode_fixed _ _ _ _ rfl
  · rw [serializeFields_cons, ArrayU8N.ser' 48 48#usize rfl (by decide) x.pubkey, ex_ok_bind,
      serializeFields_cons, ArrayU8N.ser' 32 32#usize rfl (by decide) x.withdrawal_credentials,
      ex_ok_bind, serializeFields_cons, U64.ser x.amount, ex_ok_bind, serializeFields_cons,
      ArrayU8N.ser' 96 96#usize rfl (by decide) x.signature, ex_ok_bind, serializeFields_nil]
    rfl
  · rw [← hc, ddEnc_size]; omega

/-- A `DepositData` is fixed-size. -/
theorem DepositData.is_fixed_size :
    libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode.is_fixed_size =
      ok true := by
  simp [libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size]

/-- A `DepositData` is written in place. -/
theorem DepositData.has_write_fixed :
    libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      ok true := by
  simp [libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed]

/-- A `DepositData` takes 184 bytes. -/
theorem DepositData.fixed_size :
    libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode.fixed_size =
      ok 184#usize := by
  simp only [libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode.fixed_size,
    DepositData.is_fixed_size, libssz_types.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

/-- `ssz_write_fixed` of `DepositData` overwrites a 184-byte segment with `ddEnc x`. -/
theorem DepositData.ssz_write_fixed.bytes_spec (x : libssz_types.verif_example.DepositData)
    (out : Slice Std.U8) (h : out.length = 184) :
    libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out
      ⦃ out' => bytes out'.val = ddEnc x ⦄ := by
  unfold libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode.ssz_write_fixed
  simp only [DepositData.has_write_fixed, libssz_types.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.U64.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok, ↓reduceIte]
  step with core.slice.Slice.split_at_mut.spec
    as ⟨ a1, r1, back1, hal1, hrl1, hav1, hrv1, hback1 ⟩
  step with ArrayU8N.wr 48#usize (by simp) x.pubkey a1 (by scalar_tac) as ⟨ c1, hc1 ⟩
  have hcl1 : c1.length = 48 := by rw [slice_len_of_bytes hc1]; simp
  step with core.slice.Slice.split_at_mut.spec
    as ⟨ a2, r2, back2, hal2, hrl2, hav2, hrv2, hback2 ⟩
  step with ArrayU8N.wr 32#usize (by simp) x.withdrawal_credentials a2 (by scalar_tac)
    as ⟨ c2, hc2 ⟩
  have hcl2 : c2.length = 32 := by rw [slice_len_of_bytes hc2]; simp
  step with core.slice.Slice.split_at_mut.spec
    as ⟨ a3, r3, back3, hal3, hrl3, hav3, hrv3, hback3 ⟩
  step with U64.ssz_write_fixed.bytes_spec x.amount a3 (by scalar_tac) as ⟨ c3, hc3 ⟩
  have hcl3 : c3.length = 8 := by rw [slice_len_of_bytes hc3]; simp [uintBytes_size]
  step with ArrayU8N.wr 96#usize (by simp) x.signature r3 (by scalar_tac) as ⟨ c4, hc4 ⟩
  have hcl4 : c4.length = 96 := by rw [slice_len_of_bytes hc4]; simp
  have e3 := hback3 c3 c4 (by scalar_tac) (by scalar_tac)
  have e2 := hback2 c2 (back3 (c3, c4)) (by scalar_tac) (by scalar_tac)
  have e1 := hback1 c1 (back2 (c2, back3 (c3, c4))) (by scalar_tac) (by scalar_tac)
  rw [e1.1, bytes_append, hc1, e2.1, bytes_append, hc2, e3.1, bytes_append, hc3, hc4, ddEnc]
  simp only [Array.append_assoc]

/-- `DepositData::ssz_append` appends `ddEnc x`. -/
theorem DepositData.ssz_append.bytes_spec (x : libssz_types.verif_example.DepositData)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 184 ≤ Usize.max) :
    libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => bytes buf'.val = bytes buf.val ++ ddEnc x ⦄ := by
  unfold libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [DepositData.has_write_fixed, DepositData.fixed_size, bind_ok, ↓reduceIte]
  exact append_via_write_fixed _ x (ddEnc x) 184#usize buf (ddEnc_size x)
    (fun out ho => DepositData.ssz_write_fixed.bytes_spec x out ho) h

/-- **`DepositData` encode ≡ EthLib.** -/
theorem DepositData.encode.agrees (x : libssz_types.verif_example.DepositData)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + 184 ≤ Usize.max) :
    libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container ddNames ddFields) (ddV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  apply WP.spec_mono (DepositData.ssz_append.bytes_spec x buf h)
  intro b' hb'
  exact ⟨_, DepositData.ethlib_encode x, hb'⟩

/-! ## Vectors of fixed-size items -/

/-- The first `k` parts of a run of `w`-byte parts are its first `w * k` bytes. -/
theorem concatParts_take (w : Nat) :
    ∀ (L : List Bytes), (∀ p ∈ L, p.size = w) → ∀ k,
      (concatParts L).toList.take (w * k) = (concatParts (L.take k)).toList := by
  intro L
  induction L with
  | nil => intro _ k; simp [concatParts]
  | cons p rest ih =>
    intro hw k
    cases k with
    | zero => simp [concatParts]
    | succ k =>
      have hp : p.toList.length = w := by simp [hw p (by simp)]
      simp only [concatParts, List.take_succ_cons, Array.toList_append, List.take_append, hp]
      rw [List.take_of_length_le (by rw [hp]; exact Nat.le_mul_of_pos_right _ (by omega)),
        show w * (k + 1) - w = w * k by rw [Nat.mul_succ]; omega,
        ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)) k]

/-- One more part goes at the end. -/
theorem concatParts_append_one (l : List Bytes) (a : Bytes) :
    concatParts (l ++ [a]) = concatParts l ++ a := by
  induction l with
  | nil => simp [concatParts]
  | cons p rest ih => simp [concatParts, ih, Array.append_assoc]

/-- The loop of `SszVector<T, N>::ssz_write_fixed`: item `i` goes to bytes `w * i` to
`w * (i + 1)`. -/
theorem SszVector.write_loop {T : Type} {N : Std.Usize} (inst : libssz_codec.encode.SszEncode T)
    (enc : T → Bytes) (w : Std.Usize) (hw : 0 < w.val) (hsz : ∀ t, (enc t).size = w.val)
    (hwr : ∀ t (out : Slice Std.U8), out.length = w.val →
      inst.ssz_write_fixed t out ⦃ out' => bytes out'.val = enc t ⦄)
    (v : libssz_types.vector.SszVector T N) (out : Slice Std.U8) (i : Std.Usize)
    (hl : out.length = w.val * v.length) (hi : i.val ≤ v.length)
    (hpre : (out.val.map byte).take (w.val * i.val) =
      (concatParts (v.val.map enc)).toList.take (w.val * i.val)) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_write_fixed_loop
      inst v out w i ⦃ out' => bytes out'.val = concatParts (v.val.map enc) ⦄ := by
  have hall : ∀ p ∈ v.val.map enc, p.size = w.val := by
    intro p hp; simp only [List.mem_map] at hp; obtain ⟨t, _, rfl⟩ := hp; exact hsz t
  unfold libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_write_fixed_loop
  simp only [step_simps]
  spec_split
  · have hlt : i.val < v.val.length := by scalar_tac
    have hmul : w.val * (i.val + 1) ≤ w.val * v.val.length := Nat.mul_le_mul_left _ hlt
    step as ⟨ st, hst ⟩
    step as ⟨ t, ht ⟩
    step as ⟨ e, he ⟩
    step as ⟨ s, back, hs, hsl, hback ⟩
    step with hwr t s (by scalar_tac) as ⟨ s1, hencv ⟩
    step as ⟨ i3, hi3 ⟩
    have hs1v : s1.val.map byte = (enc t).toList := by
      have := congrArg Array.toList hencv
      simpa [bytes] using this
    have hs1l : s1.val.length = w.val := by
      have := congrArg List.length hs1v; simpa [hsz] using this
    apply SszVector.write_loop inst enc w hw hsz hwr v _ i3 (by simp [hback, hl])
      (by scalar_tac)
    have hstv : st.val = w.val * i.val := by rw [hst, Nat.mul_comm]
    have hle : w.val * i.val + s1.val.length ≤ out.val.length := by
      rw [hs1l]; simp only [Slice.length, alloc.vec.Vec.length] at hl; rw [Nat.mul_succ] at hmul
      omega
    have hle' : w.val * i.val + (enc t).toList.length ≤ (out.val.map byte).length := by
      simpa [hs1l, hsz] using hle
    rw [hback, Slice.setSlice!_val, hstv, map_setSlice! _ _ _ _ hle, hs1v,
      setSlice!_eq _ _ _ hle', hi3]
    have hwi : w.val * (i.val + 1) = w.val * i.val + (enc t).toList.length := by
      simp [hsz, Nat.mul_succ]
    rw [hwi, List.take_left' (by simp; omega), hpre,
      concatParts_take w.val _ hall, ← hwi, concatParts_take w.val _ hall,
      List.take_add_one, List.getElem?_eq_getElem (by simpa using hlt)]
    simp [concatParts_append_one, ht]
  · have hiv : i.val = v.length := by scalar_tac
    simp only [WP.spec_ok]
    have hsize : (concatParts (v.val.map enc)).toList.length = w.val * v.length := by
      simp [concatParts_size w.val _ hall, Nat.mul_comm, alloc.vec.Vec.length]
    rw [hiv, List.take_of_length_le (by simp only [Slice.length] at hl; simp [hl]),
      List.take_of_length_le (by rw [hsize])] at hpre
    apply Array.toList_inj.mp
    simp [bytes, hpre]
termination_by v.length - i.val
decreasing_by scalar_decr_tac

/-- `SszVector<T, N>::ssz_write_fixed` writes the items end to end, for `w`-byte items written
in place. -/
theorem SszVector.write_spec {T : Type} {N : Std.Usize} (inst : libssz_codec.encode.SszEncode T)
    (enc : T → Bytes) (w : Std.Usize) (hw : 0 < w.val) (hsz : ∀ t, (enc t).size = w.val)
    (hfs : inst.fixed_size = ok w) (hhw : inst.ssz_has_write_fixed = ok true)
    (hwr : ∀ t (out : Slice Std.U8), out.length = w.val →
      inst.ssz_write_fixed t out ⦃ out' => bytes out'.val = enc t ⦄)
    (v : libssz_types.vector.SszVector T N) (out : Slice Std.U8)
    (hl : out.length = w.val * v.length) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_write_fixed inst v out
      ⦃ out' => bytes out'.val = concatParts (v.val.map enc) ⦄ := by
  unfold libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_write_fixed
  have hne : (w != 0#usize) = true := by
    simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at hw; simp at hw
  simp only [hfs, hhw, bind_ok, ↓reduceIte, hne]
  exact SszVector.write_loop inst enc w hw hsz hwr v out 0#usize hl (by simp) (by simp)

/-- EthLib on a vector of fixed-size items: the concatenation of their encodings. -/
theorem serialize_vector_fixed (d : Desc) (hd : d.isFixed = true) (n : Nat)
    (vs : List Value) (P : List Bytes) (hP : serializeEach d vs = .ok P) (w : Nat)
    (hw : ∀ p ∈ P, p.size = w) (hl : vs.length = n) (hsz : w * P.length < 2 ^ 32) :
    serialize (.vector d n) (.seq vs) = .ok (concatParts P) := by
  rw [serialize]
  simp only [hl, beq_self_eq_true, ↓reduceIte, serializeSequence, hP]
  show assemble (P.map fun _ => d.isFixed) P = _
  rw [hd, assemble_inline_eq, concatParts_size w _ hw]
  have : ¬ (P.length * w ≥ 2 ^ (8 * bytesPerOffset)) := by
    simp only [bytesPerOffset]; norm_num; rw [Nat.mul_comm]; omega
  simp only [this, ↓reduceIte]

/-! ## `Deposit` -/

/-- What libssz writes for a `Deposit`: its proof roots, then the data. -/
def depEnc (x : libssz_types.verif_example.Deposit) : Bytes :=
  concatParts (x.proof.val.map fun a => bytes a.val) ++ ddEnc x.data

private theorem proof_parts (x : libssz_types.verif_example.Deposit) :
    ∀ p ∈ x.proof.val.map (fun a : Std.Array Std.U8 32#usize => bytes a.val), p.size = 32 := by
  intro p hp
  simp only [List.mem_map] at hp
  obtain ⟨a, _, rfl⟩ := hp
  simp

/-- A `Deposit` with 33 proof roots takes 1240 bytes. -/
theorem depEnc_size (x : libssz_types.verif_example.Deposit) (hp : x.proof.length = 33) :
    (depEnc x).size = 1240 := by
  simp only [depEnc, Array.size_append, concatParts_size 32 _ (proof_parts x), ddEnc_size,
    List.length_map]
  simp only [alloc.vec.Vec.length] at hp
  omega

/-- EthLib encodes a `Deposit` with 33 proof roots as `depEnc`. -/
theorem Deposit.ethlib_encode (x : libssz_types.verif_example.Deposit)
    (hp : x.proof.length = 33) :
    serialize (.container depNames depFields) (depV x) = .ok (depEnc x) := by
  have hv : serialize (.vector (.byteVector 32) 33) (bytesSeqV x.proof) =
      .ok (concatParts (x.proof.val.map fun a => bytes a.val)) := by
    rw [bytesSeqV, show (x.proof.val.map fun a => Value.bytes (bytes a.val)) =
      x.proof.val.map (fun a : Std.Array Std.U8 32#usize => Value.bytes (bytes a.val)) from rfl]
    apply serialize_vector_fixed _ rfl 33 _ _
      (serializeEach_of _ (fun a : Std.Array Std.U8 32#usize => Value.bytes (bytes a.val))
        (fun a => bytes a.val) x.proof.val
        (fun a _ => ArrayU8N.ser' 32 32#usize rfl (by decide) a)) 32 (proof_parts x)
    · simpa [alloc.vec.Vec.length] using hp
    · simp only [List.length_map]; simp only [alloc.vec.Vec.length] at hp; omega
  have hc : depEnc x = concatParts [concatParts (x.proof.val.map fun a => bytes a.val),
      ddEnc x.data] := by
    simp [depEnc, concatParts]
  rw [depV, depFields, hc]
  apply eth_encode_fixed _ _ _ _ (by simp only [List.map_cons, List.map_nil]; rfl)
  · rw [serializeFields_cons, hv, ex_ok_bind, serializeFields_cons, DepositData.ethlib_encode,
      ex_ok_bind, serializeFields_nil]
    rfl
  · rw [← hc, depEnc_size x hp]; omega

/-- The 33 proof roots of a `Deposit` take 1056 bytes. -/
theorem SszVectorRoot.fixed_size :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.fixed_size 33#usize
      (libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode 32#usize) = ok 1056#usize := by
  simp only [libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

/-- A `Deposit` is fixed-size. -/
theorem Deposit.is_fixed_size :
    libssz_types.verif_example.Deposit.Insts.LibsszEncodeSszEncode.is_fixed_size = ok true := by
  simp [libssz_types.verif_example.Deposit.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.is_fixed_size,
    DepositData.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.is_fixed_size]

/-- A `Deposit` is written in place. -/
theorem Deposit.has_write_fixed :
    libssz_types.verif_example.Deposit.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      ok true := by
  simp [libssz_types.verif_example.Deposit.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed,
    DepositData.has_write_fixed,
    libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed]

/-- A `Deposit` takes 1240 bytes. -/
theorem Deposit.fixed_size :
    libssz_types.verif_example.Deposit.Insts.LibsszEncodeSszEncode.fixed_size =
      ok 1240#usize := by
  simp only [libssz_types.verif_example.Deposit.Insts.LibsszEncodeSszEncode.fixed_size,
    Deposit.is_fixed_size, SszVectorRoot.fixed_size, DepositData.fixed_size, bind_ok,
    ↓reduceIte]
  apply ok_of_spec
  step*

/-- `ssz_write_fixed` of a `Deposit` with 33 proof roots overwrites a 1240-byte segment with
`depEnc x`. -/
theorem Deposit.ssz_write_fixed.bytes_spec (x : libssz_types.verif_example.Deposit)
    (hp : x.proof.length = 33) (out : Slice Std.U8) (h : out.length = 1240) :
    libssz_types.verif_example.Deposit.Insts.LibsszEncodeSszEncode.ssz_write_fixed x out
      ⦃ out' => bytes out'.val = depEnc x ⦄ := by
  unfold libssz_types.verif_example.Deposit.Insts.LibsszEncodeSszEncode.ssz_write_fixed
  simp only [Deposit.has_write_fixed, SszVectorRoot.fixed_size, bind_ok, ↓reduceIte]
  step with core.slice.Slice.split_at_mut.spec out 1056#usize (by rw [h]; decide)
    as ⟨ a1, r1, back1, hal1, hrl1, hav1, hrv1, hback1 ⟩
  step with SszVector.write_spec (libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode 32#usize)
    (fun a => bytes a.val) 32#usize (by decide) (by simp) rfl rfl
    (fun t out ho => ArrayU8N.wr 32#usize (by simp) t out ho) x.proof a1
    (by simp only [alloc.vec.Vec.length] at hp ⊢; scalar_tac) as ⟨ c1, hc1 ⟩
  have hcl1 : c1.length = 1056 := by
    rw [slice_len_of_bytes hc1, concatParts_size 32 _ (proof_parts x)]
    simp only [List.length_map]; simp only [alloc.vec.Vec.length] at hp; omega
  step with DepositData.ssz_write_fixed.bytes_spec x.data r1 (by scalar_tac) as ⟨ c2, hc2 ⟩
  have hcl2 : c2.length = 184 := by rw [slice_len_of_bytes hc2, ddEnc_size]
  have e1 := hback1 c1 c2 (by scalar_tac) (by scalar_tac)
  rw [e1.1, bytes_append, hc1, hc2, depEnc]

/-- `Deposit::ssz_append` appends `depEnc x`, for 33 proof roots. -/
theorem Deposit.ssz_append.bytes_spec (x : libssz_types.verif_example.Deposit)
    (hp : x.proof.length = 33) (buf : alloc.vec.Vec Std.U8) (h : buf.length + 1240 ≤ Usize.max) :
    libssz_types.verif_example.Deposit.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => bytes buf'.val = bytes buf.val ++ depEnc x ⦄ := by
  unfold libssz_types.verif_example.Deposit.Insts.LibsszEncodeSszEncode.ssz_append
  simp only [Deposit.has_write_fixed, Deposit.fixed_size, bind_ok, ↓reduceIte]
  exact append_via_write_fixed _ x (depEnc x) 1240#usize buf (depEnc_size x hp)
    (fun out ho => Deposit.ssz_write_fixed.bytes_spec x hp out ho) h

/-- **`Deposit` encode ≡ EthLib**, for 33 proof roots. -/
theorem Deposit.encode.agrees (x : libssz_types.verif_example.Deposit)
    (hp : x.proof.length = 33) (buf : alloc.vec.Vec Std.U8) (h : buf.length + 1240 ≤ Usize.max) :
    libssz_types.verif_example.Deposit.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container depNames depFields) (depV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  apply WP.spec_mono (Deposit.ssz_append.bytes_spec x hp buf h)
  intro b' hb'
  exact ⟨_, Deposit.ethlib_encode x hp, hb'⟩

/-! ## `AttesterSlashing` -/

/-- An `IndexedAttestation` is variable-size. -/
theorem IA.is_fixed_size :
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode.is_fixed_size =
      ok false := by
  simp [libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode.is_fixed_size,
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.is_fixed_size]

/-- An `IndexedAttestation` is not written in place. -/
theorem IA.has_write_fixed :
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed =
      ok false := by
  unfold
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed
  simp [libssz_types.libssz.encode.SszEncode.ssz_has_write_fixed.default,
    libssz_codec.encode.SszEncode.ssz_has_write_fixed.default]

/-- What libssz writes for an `AttesterSlashing`: two offsets, then the two attestations. -/
def asEnc (x : libssz_types.verif_example.AttesterSlashing) : Bytes :=
  uintBytes 4 8 ++ uintBytes 4 (8 + (iaEnc x.attestation_1).size) ++ iaEnc x.attestation_1 ++
    iaEnc x.attestation_2

/-- An `AttesterSlashing` takes 8 bytes and its two attestations. -/
theorem asEnc_size (x : libssz_types.verif_example.AttesterSlashing) :
    (asEnc x).size = 8 + (iaEnc x.attestation_1).size + (iaEnc x.attestation_2).size := by
  simp only [asEnc, Array.size_append, uintBytes_size]

private theorem AS.encoded_len.spec (x : libssz_types.verif_example.AttesterSlashing)
    (h : 8 + (iaEnc x.attestation_1).size + (iaEnc x.attestation_2).size ≤ Usize.max) :
    libssz_types.verif_example.AttesterSlashing.Insts.LibsszEncodeSszEncode.encoded_len x
      ⦃ _ => True ⦄ := by
  have h1 := iaEnc_size x.attestation_1
  have h2 := iaEnc_size x.attestation_2
  have e1 := IA.encoded_len.spec x.attestation_1 (by omega)
  have e2 := IA.encoded_len.spec x.attestation_2 (by omega)
  unfold libssz_types.verif_example.AttesterSlashing.Insts.LibsszEncodeSszEncode.encoded_len
  simp only [IA.is_fixed_size, bind_ok, ↓reduceIte, Bool.false_eq_true]
  step with e1 as ⟨ n1, hn1 ⟩
  step*

/-- **`AttesterSlashing::ssz_append`** appends `asEnc x`. -/
theorem AttesterSlashing.ssz_append.bytes_spec (x : libssz_types.verif_example.AttesterSlashing)
    (buf : alloc.vec.Vec Std.U8) (h : buf.length + (asEnc x).size ≤ Usize.max) :
    libssz_types.verif_example.AttesterSlashing.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => bytes buf'.val = bytes buf.val ++ asEnc x ⦄ := by
  have hsize := asEnc_size x
  unfold libssz_types.verif_example.AttesterSlashing.Insts.LibsszEncodeSszEncode.ssz_append
    libssz_types.verif_example.AttesterSlashing.Insts.LibsszEncodeSszEncode.ssz_has_write_fixed
    libssz_types.verif_example.AttesterSlashing.Insts.LibsszEncodeSszEncode.is_fixed_size
  simp only [IA.is_fixed_size, IA.has_write_fixed, bind_ok, ↓reduceIte, Bool.false_eq_true]
  simp only [libssz_types.libssz.encode.ContainerEncoder.with_capacity,
    libssz.encode.ContainerEncoder.with_capacity,
    libssz_types.libssz.encode.ContainerEncoder.append_variable,
    libssz.encode.ContainerEncoder.append_variable,
    libssz_types.libssz.encode.ContainerEncoder.finalize,
    libssz.encode.ContainerEncoder.finalize]
  step*
  step with AS.encoded_len.spec x (by omega) as ⟨ tot ⟩
  step with with_capacity.spec buf fixed_part_len tot (by scalar_tac)
    as ⟨ e0, back0, hinv0, hback0 ⟩
  rw [show fixed_part_len.val = 8 by scalar_tac] at hinv0
  step with append_variable.spec_at
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode iaEnc x.attestation_1
    (IndexedAttestation.ssz_append.bytes_spec x.attestation_1) _ _ 8 _ _ hinv0 (by simp)
    (by rw [hinv0.length]; simp at h hsize ⊢; omega)
    as ⟨ e1, bk1, hinv1, hbk1 ⟩
  step with append_variable.spec_at
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode iaEnc x.attestation_2
    (IndexedAttestation.ssz_append.bytes_spec x.attestation_2) _ _ 8 _ _ hinv1
    (by simp [uintBytes_size])
    (by rw [hinv1.length]; simp at h hsize ⊢; omega)
    as ⟨ e2, bk2, hinv2, hbk2 ⟩
  step with finalize.spec _ _ 8 _ _ hinv2 (by simp [uintBytes_size]) as ⟨ ce, hce ⟩
  simp only [hback0, hbk1, hbk2]
  apply Array.toList_inj.mp
  simp only [bytes, Array.toList_append, hce, asEnc, List.toList_toArray]
  simp

/-- What EthLib gives for an `AttesterSlashing` with at most 2048 indices in each attestation:
`asEnc x`. -/
theorem AttesterSlashing.ethlib_encode (x : libssz_types.verif_example.AttesterSlashing)
    (h1 : x.attestation_1.attesting_indices.length ≤ 2048)
    (h2 : x.attestation_2.attesting_indices.length ≤ 2048) :
    serialize (.container asNames asFields) (asV x) = .ok (asEnc x) := by
  have hs1 := iaEnc_size x.attestation_1
  have hs2 := iaEnc_size x.attestation_2
  rw [asV, serialize]
  simp only [serializeStruct, asFields]
  rw [serializeFields_cons, IndexedAttestation.ethlib_encode _ h1, ex_ok_bind,
    serializeFields_cons, IndexedAttestation.ethlib_encode _ h2, ex_ok_bind, serializeFields_nil]
  simp only [pure, Except.pure, ex_ok_bind]
  have hf : [Desc.container iaNames iaFields, Desc.container iaNames iaFields].map
      Desc.isFixed = [false, false] := by decide
  rw [hf, assemble]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, headWidth, headWidthFrom, bodyWidth,
    bodyWidthFrom, headOf, headOfFrom, bodiesOf, bodiesOfFrom, ↓reduceIte, bytesPerOffset,
    Bool.false_eq_true]
  split
  · rename_i hc
    exfalso
    simp only [alloc.vec.Vec.length] at h1 h2 hs1 hs2
    simp at hc
    omega
  · simp [asEnc, pure, Except.pure]

/-- **`AttesterSlashing` encode ≡ EthLib**, for at most 2048 indices in each attestation. -/
theorem AttesterSlashing.encode.agrees (x : libssz_types.verif_example.AttesterSlashing)
    (h1 : x.attestation_1.attesting_indices.length ≤ 2048)
    (h2 : x.attestation_2.attesting_indices.length ≤ 2048) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + (8 + (228 + 8 * x.attestation_1.attesting_indices.length) +
      (228 + 8 * x.attestation_2.attesting_indices.length)) ≤ Usize.max) :
    libssz_types.verif_example.AttesterSlashing.Insts.LibsszEncodeSszEncode.ssz_append x buf
      ⦃ buf' => ∃ enc, serialize (.container asNames asFields) (asV x) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  apply WP.spec_mono (AttesterSlashing.ssz_append.bytes_spec x buf
    (by rw [asEnc_size, iaEnc_size, iaEnc_size]; exact h))
  intro buf' hb'
  exact ⟨_, AttesterSlashing.ethlib_encode x h1 h2, hb'⟩

end Libssz.SszTypes
