module
public import Libssz.SszTypes.Proofs.PayloadCodec
public import Libssz.SszTypes.Proofs.Blocks

@[expose] public section

/-!
# The decode of the attestation and deposit containers (phase0)

`DepositData`, `Deposit`, `IndexedAttestation`, `Attestation`, `PendingAttestation` and
`AttesterSlashing` derive `SszDecode`, as do `Checkpoint` and `AttestationData` of the tree
extraction.
For every input under 4 GiB, `from_ssz_bytes` accepts what EthLib accepts, with the same value,
and rejects the rest with a matching error (`ErrMatch`).

`Attestation` and `PendingAttestation` also need `8 · len` within `usize`, where `len` is the
input length: past that the bitlist decode reports `usize::MAX` in place of its bit count.
On 64-bit platforms the bound under 4 GiB implies it (`spec64`); on 32-bit it only excludes
inputs of 512 MiB and more, far above the 257 bytes of a full bitlist.

libssz reads the first offset before the fixed fields that follow it, while EthLib reads every
fixed field first.
The two orders agree because a fixed field here always decodes.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Ssz
open Libssz.Proofs

namespace Libssz.SszTypes

/-! ## `DepositData` -/

/-- `DepositData` has a fixed size. -/
theorem DepositData.dec_is_fixed_size :
    libssz_types.verif_example.DepositData.Insts.LibsszDecodeSszDecode.is_fixed_size =
      ok true := by
  simp [libssz_types.verif_example.DepositData.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.is_fixed_size]

/-- `DepositData` takes 184 bytes. -/
theorem DepositData.dec_fixed_size :
    libssz_types.verif_example.DepositData.Insts.LibsszDecodeSszDecode.fixed_size =
      ok 184#usize := by
  simp only [libssz_types.verif_example.DepositData.Insts.LibsszDecodeSszDecode.fixed_size,
    DepositData.dec_is_fixed_size, libssz_types.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_types.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

/-- **`DepositData` decode ≡ EthLib**, for every input shorter than 2³² bytes. -/
theorem DepositData.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.verif_example.DepositData.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees ddV r (deserialize (.container ddNames ddFields) (bytes s.val)) ⦄ := by
  rw [eth_decode_fixed ddNames ddFields [48, 32, 8, 96] rfl _ (by rw [bytes_size]; exact hs)]
  simp only [bytes_size, cuts, ddFields, List.sum_cons, List.sum_nil, Nat.reduceAdd]
  unfold libssz_types.verif_example.DepositData.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  simp only [DepositData.dec_is_fixed_size, DepositData.dec_fixed_size, bind_ok, ↓reduceIte]
  have hl := Slice.len_val s
  by_cases hne : s.length ≠ 184
  · have : (s.len != 184#usize) = true := by simp; scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, hne, ne_eq, not_false_eq_true, Agrees]
    have := ErrMatch.fixedLength 184#usize s.len
    rw [hl] at this
    exact this
  have hl' : s.val.length = 184 := by simp [Slice.length] at hne; exact hne
  have : ¬ (s.len != 184#usize) = true := by simp; scalar_tac
  simp only [this, Bool.false_eq_true, ↓reduceIte, hl', ne_eq, not_true_eq_false,
    libssz_types.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_types.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok]
  rw [deserializeFields, deserializeFields, deserializeFields, deserializeFields,
    deserializeFields]
  fixed_field s1 r1 hr1 := s, 48#usize from (List.drop_zero (l := s.val)).symm
    using ArrayU8N.from_ssz_bytes.spec 48#usize
  fixed_field s2 r2 hr2 := r1, 32#usize from hr1 using ArrayU8N.from_ssz_bytes.spec 32#usize
  fixed_field s3 r3 hr3 := r2, 8#usize from hr2 using U64.dec
  fixed_field s4 r4 hr4 := r3, 96#usize from hr3 using ArrayU8N.from_ssz_bytes.spec 96#usize
  simp only [WP.spec_ok, Except.pure, ex_ok_bind, Agrees]
  rfl

/-! ## `Deposit` -/

/-- `Deposit` has a fixed size. -/
theorem Deposit.dec_is_fixed_size :
    libssz_types.verif_example.Deposit.Insts.LibsszDecodeSszDecode.is_fixed_size = ok true := by
  simp [libssz_types.verif_example.Deposit.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.is_fixed_size,
    DepositData.dec_is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.is_fixed_size]

/-- The 33 proof roots of a `Deposit` take 1056 bytes. -/
theorem SszVectorRoot.dec_fixed_size :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.fixed_size 33#usize
      (libssz_types.ArrayU8N.Insts.LibsszDecodeSszDecode 32#usize) = ok 1056#usize := by
  simp only [libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

/-- `Deposit` takes 1240 bytes. -/
theorem Deposit.dec_fixed_size :
    libssz_types.verif_example.Deposit.Insts.LibsszDecodeSszDecode.fixed_size =
      ok 1240#usize := by
  simp only [libssz_types.verif_example.Deposit.Insts.LibsszDecodeSszDecode.fixed_size,
    Deposit.dec_is_fixed_size, SszVectorRoot.dec_fixed_size, DepositData.dec_fixed_size,
    bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

/-- **`Deposit` decode ≡ EthLib**, for every input shorter than 2³² bytes. -/
theorem Deposit.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.verif_example.Deposit.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees depV r (deserialize (.container depNames depFields) (bytes s.val)) ⦄ := by
  rw [eth_decode_fixed depNames depFields [1056, 184] rfl _ (by rw [bytes_size]; exact hs)]
  simp only [bytes_size, cuts, depFields, List.sum_cons, List.sum_nil, Nat.reduceAdd]
  unfold libssz_types.verif_example.Deposit.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  simp only [Deposit.dec_is_fixed_size, Deposit.dec_fixed_size, bind_ok, ↓reduceIte]
  have hl := Slice.len_val s
  by_cases hne : s.length ≠ 1240
  · have : (s.len != 1240#usize) = true := by simp; scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, hne, ne_eq, not_false_eq_true, Agrees]
    have := ErrMatch.fixedLength 1240#usize s.len
    rw [hl] at this
    exact this
  have hl' : s.val.length = 1240 := by simp [Slice.length] at hne; exact hne
  have : ¬ (s.len != 1240#usize) = true := by simp; scalar_tac
  simp only [this, Bool.false_eq_true, ↓reduceIte, hl', ne_eq, not_true_eq_false,
    SszVectorRoot.dec_fixed_size, DepositData.dec_fixed_size, bind_ok]
  rw [deserializeFields, deserializeFields, deserializeFields]
  fixed_field s1 r1 hr1 := s, 1056#usize from (List.drop_zero (l := s.val)).symm
    using SszVectorU8M.from_ssz_bytes.spec 32#usize 33#usize (by decide) (by decide)
      (by scalar_tac)
  fixed_field s2 r2 hr2 := r1, 184#usize from hr1 using DepositData.from_ssz_bytes.spec
  simp only [WP.spec_ok, Except.pure, ex_ok_bind, Agrees]
  rfl

/-! ## `Checkpoint` and `AttestationData` of the tree extraction -/

/-- `Checkpoint` of the tree extraction has a fixed size. -/
theorem mCheckpoint.dec_is_fixed_size :
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode.is_fixed_size =
      ok true := by
  simp [libssz_merkle.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.is_fixed_size]

/-- `Checkpoint` of the tree extraction takes 40 bytes. -/
theorem mCheckpoint.dec_fixed_size :
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode.fixed_size =
      ok 40#usize := by
  simp only [libssz_merkle.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode.fixed_size,
    mCheckpoint.dec_is_fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

/-- **`Checkpoint` (tree extraction) decode ≡ EthLib**, for every input shorter than 2³²
bytes. -/
theorem mCheckpoint.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode.from_ssz_bytes s ⦃ r =>
      Agrees Libssz.Merkle.cpV r (deserialize (.container cpNames cpFields) (bytes s.val)) ⦄ := by
  rw [eth_decode_fixed cpNames cpFields [8, 32] rfl _ (by rw [bytes_size]; exact hs)]
  simp only [bytes_size, cuts, cpFields, List.sum_cons, List.sum_nil, Nat.reduceAdd]
  unfold libssz_merkle.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  simp only [mCheckpoint.dec_is_fixed_size, mCheckpoint.dec_fixed_size, bind_ok, ↓reduceIte]
  have hl := Slice.len_val s
  by_cases hne : s.length ≠ 40
  · have : (s.len != 40#usize) = true := by simp; scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, hne, ne_eq, not_false_eq_true, Agrees]
    have := ErrMatch.fixedLength 40#usize s.len
    rw [hl] at this
    exact this
  have hl' : s.val.length = 40 := by simp [Slice.length] at hne; exact hne
  have : ¬ (s.len != 40#usize) = true := by simp; scalar_tac
  simp only [this, Bool.false_eq_true, ↓reduceIte, hl', ne_eq, not_true_eq_false,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok]
  rw [deserializeFields, deserializeFields, deserializeFields]
  fixed_field s1 r1 hr1 := s, 8#usize from (List.drop_zero (l := s.val)).symm using U64.dec
  fixed_field s2 r2 hr2 := r1, 32#usize from hr1 using ArrayU8N.from_ssz_bytes.spec 32#usize
  simp only [WP.spec_ok, Except.pure, ex_ok_bind, Agrees]
  rfl

/-- `AttestationData` of the tree extraction has a fixed size. -/
theorem mAD.dec_is_fixed_size :
    libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode.is_fixed_size =
      ok true := by
  simp [libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode.is_fixed_size,
    mCheckpoint.dec_is_fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.is_fixed_size]

/-- `AttestationData` of the tree extraction takes 128 bytes. -/
theorem mAD.dec_fixed_size :
    libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode.fixed_size =
      ok 128#usize := by
  simp only [libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode.fixed_size,
    mAD.dec_is_fixed_size, mCheckpoint.dec_fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok, ↓reduceIte]
  apply ok_of_spec
  step*

/-- **`AttestationData` (tree extraction) decode ≡ EthLib**, for every input shorter than 2³²
bytes. -/
theorem mAD.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode.from_ssz_bytes s
      ⦃ r => Agrees Libssz.Merkle.adV r
        (deserialize (.container adNames adFields) (bytes s.val)) ⦄ := by
  rw [eth_decode_fixed adNames adFields [8, 8, 32, 40, 40] rfl _ (by rw [bytes_size]; exact hs)]
  simp only [bytes_size, cuts, adFields, List.sum_cons, List.sum_nil, Nat.reduceAdd]
  unfold libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  simp only [mAD.dec_is_fixed_size, mAD.dec_fixed_size, bind_ok, ↓reduceIte]
  have hl := Slice.len_val s
  by_cases hne : s.length ≠ 128
  · have : (s.len != 128#usize) = true := by simp; scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, hne, ne_eq, not_false_eq_true, Agrees]
    have := ErrMatch.fixedLength 128#usize s.len
    rw [hl] at this
    exact this
  have hl' : s.val.length = 128 := by simp [Slice.length] at hne; exact hne
  have : ¬ (s.len != 128#usize) = true := by simp; scalar_tac
  simp only [this, Bool.false_eq_true, ↓reduceIte, hl', ne_eq, not_true_eq_false,
    mCheckpoint.dec_fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok]
  rw [deserializeFields, deserializeFields, deserializeFields, deserializeFields,
    deserializeFields, deserializeFields]
  fixed_field s1 r1 hr1 := s, 8#usize from (List.drop_zero (l := s.val)).symm using U64.dec
  fixed_field s2 r2 hr2 := r1, 8#usize from hr1 using U64.dec
  fixed_field s3 r3 hr3 := r2, 32#usize from hr2 using ArrayU8N.from_ssz_bytes.spec 32#usize
  fixed_field s4 r4 hr4 := r3, 40#usize from hr3 using mCheckpoint.from_ssz_bytes.spec
  fixed_field s5 r5 hr5 := r4, 40#usize from hr4 using mCheckpoint.from_ssz_bytes.spec
  simp only [WP.spec_ok, Except.pure, ex_ok_bind, Agrees]
  rfl

/-! ## `IndexedAttestation` -/

/-- EthLib reads any 40 bytes as a `Checkpoint`. -/
theorem cp_deser_ok (c : Bytes) (hc : c.size = 40) :
    ∃ v, deserialize (.container cpNames cpFields) c = .ok v := by
  rw [eth_decode_fixed cpNames cpFields [8, 32] rfl _ (by omega)]
  simp only [cuts, cpFields, List.sum_cons, List.sum_nil, Nat.reduceAdd, hc, ne_eq,
    not_true_eq_false, ↓reduceIte, deserializeFields]
  have b0 : deserialize Desc.uint64 (c.extract 0 8) = _ := deserialize_uint_ok 8 _ (by simp [hc])
  rw [b0, deserialize_byteVector_ok 32 _ (by simp [hc]) (by decide)]
  exact ⟨_, rfl⟩

/-- EthLib reads any 128 bytes as an `AttestationData`. -/
theorem ad_deser_ok (c : Bytes) (hc : c.size = 128) :
    ∃ v, deserialize (.container adNames adFields) c = .ok v := by
  rw [eth_decode_fixed adNames adFields [8, 8, 32, 40, 40] rfl _ (by omega)]
  simp only [cuts, adFields, List.sum_cons, List.sum_nil, Nat.reduceAdd, hc, ne_eq,
    not_true_eq_false, ↓reduceIte, deserializeFields]
  obtain ⟨v1, h1⟩ := cp_deser_ok (c.extract 48 88) (by simp [hc])
  obtain ⟨v2, h2⟩ := cp_deser_ok (c.extract 88 128) (by simp [hc])
  have b0 : deserialize Desc.uint64 (c.extract 0 8) = _ := deserialize_uint_ok 8 _ (by simp [hc])
  have b1 : deserialize Desc.uint64 (c.extract 8 16) = _ := deserialize_uint_ok 8 _ (by simp [hc])
  rw [b0, b1, deserialize_byteVector_ok 32 _ (by simp [hc]) (by decide), h1, h2]
  exact ⟨_, rfl⟩

/-- `deserialize` in EthLib of a container of a variable-size field, an `AttestationData` and
96 bytes: the fixed part, the one offset, then the fields in order. Its fixed fields always
decode (`ad_deser_ok`). -/
theorem eth_decode_var_ad_sig (names : List String) (d0 : Desc) (hd0 : d0.fixedSize = none)
    (data : Bytes) (hsz : data.size < 2 ^ 32) :
    deserialize (.container names [d0, .container adNames adFields, .byteVector 96]) data =
      if data.size < 228 then .error (.scopeTooSmall 228 data.size) else
      if readUint data 0 4 ≠ 228 then .error (.firstOffset 228 (readUint data 0 4)) else
      (do
        let a0 ← deserialize d0 (data.extract 228 data.size)
        let a1 ← deserialize (.container adNames adFields) (data.extract 4 132)
        let a2 ← deserialize (.byteVector 96) (data.extract 132 228)
        return .seq [a0, a1, a2]) := by
  have hfs : Desc.fieldsFixedSize [d0, .container adNames adFields, .byteVector 96] = none := by
    simp [Desc.fieldsFixedSize, hd0]
  have hlw : Desc.leadingWidth [d0, .container adNames adFields, .byteVector 96] = 228 := by
    simp [adFields, cpFields, Desc.leadingWidth, Desc.fixedSize, Desc.fieldsFixedSize, hd0,
      Desc.uint64, bytesPerOffset]
  conv_lhs => rw [deserialize]
  conv_lhs => rw [deserializeStruct]
  simp only [structSlots, show ¬ (data.size ≥ 2 ^ (8 * bytesPerOffset)) by
    simp [bytesPerOffset]; omega, ↓reduceIte, structBudget, hfs, hlw]
  by_cases h228 : data.size < 228
  · simp [h228]
  have hrs : readSlots [d0, .container adNames adFields, .byteVector 96] data 0 =
      .ok ([.body (readUint data 0 4),
      .inline (data.extract 4 132), .inline (data.extract 132 228)], 228) := by
    simp only [adFields, cpFields, readSlots, Desc.fixedSize, Desc.fieldsFixedSize, hd0,
      Desc.uint64, bytesPerOffset, Nat.reduceAdd]
    simp [show ¬ (228 > data.size) by omega, show ¬ (132 > data.size) by omega,
      show ¬ (4 > data.size) by omega]
  simp only [h228, ↓reduceIte, hrs, ex_ok_bind, bodyStarts, List.isEmpty_cons, Bool.not_false]
  obtain ⟨vad, had⟩ := ad_deser_ok (data.extract 4 132)
    (by simp only [Array.size_extract]; omega)
  have b2 := deserialize_byteVector_ok 96 (data.extract 132 228)
    (by simp only [Array.size_extract]; omega)
    (by omega)
  simp only [checkInline, had, b2, ex_ok_bind, structBodies, bodyStarts, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, List.headD_cons]
  by_cases ho1 : readUint data 0 4 = 228
  swap
  · have : (readUint data 0 4 != 228) = true := by simpa using ho1
    simp only [this, ↓reduceIte, ne_eq, ho1, not_false_eq_true]
    rfl
  simp only [ho1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
  rw [offsetSpans_single]
  simp only [show ¬ (data.size < 228) by omega, ↓reduceIte, ex_ok_bind, pure, Except.pure,
    takeSlots]
  rw [show 228 + (data.size - 228) = data.size by omega]
  simp only [deserializeFields, had, b2, ex_ok_bind]
  generalize deserialize d0 (data.extract 228 data.size) = r1
  cases r1 <;> rfl

/-- A tree `AttestationData` on 128 bytes: it decodes, with EthLib's value. -/
theorem mAD.dec_ok (s : Slice Std.U8) (h : s.length = 128) :
    libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode.from_ssz_bytes s
      ⦃ r => ∃ v, r = .Ok v ∧
        deserialize (.container adNames adFields) (bytes s.val) =
          .ok (Libssz.Merkle.adV v) ⦄ := by
  apply WP.spec_mono (mAD.from_ssz_bytes.spec s (by omega))
  intro r hr
  exact Agrees.ok_of hr (ad_deser_ok _ (by rw [bytes_size]; exact h))

/-- `IndexedAttestation` has a variable size. -/
theorem IA.dec_is_fixed_size :
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszDecodeSszDecode.is_fixed_size =
      ok false := by
  simp [libssz_types.verif_example.IndexedAttestation.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.is_fixed_size]

/-- `SszList<u64, 2048>` through its decode instance, in the form `var_spec` takes. -/
theorem SszListU64_2048.dec (s' : Slice Std.U8) (hs' : s'.length < 2 ^ 32) :
    (libssz_types.list.SszList.Insts.LibsszDecodeSszDecode 2048#usize
      libssz_codec.U64.Insts.LibsszDecodeSszDecode).from_ssz_bytes s' ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList Std.U64 2048#usize =>
        .seq (l.val.map fun x => .uint x.val)) r
        (deserialize (.list Desc.uint64 2048) (bytes s'.val)) ⦄ :=
  SszListU64.from_ssz_bytes.spec 2048#usize s' hs'

/-- **`IndexedAttestation` decode ≡ EthLib**, for every input shorter than 2³² bytes. -/
theorem IndexedAttestation.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszDecodeSszDecode.from_ssz_bytes s
      ⦃ r => Agrees iaV r (deserialize (.container iaNames iaFields) (bytes s.val)) ⦄ := by
  rw [iaFields, eth_decode_var_ad_sig _ _ rfl (bytes s.val) (by rw [bytes_size]; exact hs)]
  simp only [bytes_size]
  unfold libssz_types.verif_example.IndexedAttestation.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  simp only [IA.dec_is_fixed_size,
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.is_fixed_size,
    mAD.dec_is_fixed_size, mAD.dec_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size,
    bind_ok, ↓reduceIte, Bool.false_eq_true]
  step*
  have hF228 : fixed_part_len = 228#usize := by scalar_tac
  subst hF228
  step with new.spec s 228#usize as ⟨ r0, hr0 ⟩
  have hsl : s.val.length = s.length := rfl
  have hl := Slice.len_val s
  rw [hsl]
  rcases r0 with cd | e0
  swap
  · obtain ⟨hlt, rfl⟩ := hr0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok, hlt, ↓reduceIte, Agrees]
    have := ErrMatch.fixedPart 228#usize s.len
    rw [hl] at this
    exact this
  obtain ⟨hF, hinv0⟩ := hr0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    show ¬ (s.length < 228) by omega, ↓reduceIte]
  -- `attesting_indices`: the first offset
  step with decode_fixed_part.first_spec
    (libssz_types.list.SszList.Insts.LibsszDecodeSszDecode 2048#usize
      libssz_codec.U64.Insts.LibsszDecodeSszDecode) rfl
    cd s 228 0 0 hinv0 (by omega) (by omega) as ⟨ r1, d1, hr1 ⟩
  have hfp : cd.fixed_part_len.val = 228 := hinv0.2.1
  rcases r1 with o1 | e1
  swap
  · obtain ⟨hne, g, hg, rfl⟩ := hr1
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, Agrees]
    have := ErrMatch.firstOffsetAt cd.fixed_part_len g
    rw [hfp, hg] at this
    exact this
  obtain ⟨rfl, ho1, hinv1⟩ := hr1
  simp only [bind_ok]
  -- `data`: always decodes
  step with fixed_part_ok libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode
    (.container adNames adFields) Libssz.Merkle.adV 128#usize mAD.dec_is_fixed_size
    mAD.dec_fixed_size (fun s' h => mAD.dec_ok s' h)
    d1 s 228 4 [228] 0 hinv1 (by scalar_tac) as ⟨ r2, d2, v1, hr2, hv1, hinv2 ⟩
  have e1 : deserialize (.container adNames adFields) ((bytes s.val).extract 4 132) =
      .ok (Libssz.Merkle.adV v1) := hv1
  clear hv1
  simp only [hr2, bind_ok]
  -- `signature`: always decodes
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 96#usize)
    (.byteVector 96) (fun a : Std.Array Std.U8 96#usize => .bytes (bytes a.val))
    96#usize rfl rfl (fun s' h => ArrayU8N.dec_ok 96#usize (by decide) s' h)
    d2 s 228 132 [228] 0 hinv2 (by scalar_tac) as ⟨ r3, d3, v2, hr3, hv2, hinv3 ⟩
  have e2 : deserialize (.byteVector 96) ((bytes s.val).extract 132 228) =
      .ok (.bytes (bytes v2.val)) := hv2
  clear hv2
  simp only [hr3, bind_ok]
  simp only [ho1, ne_eq, not_true_eq_false, ↓reduceIte, e1, e2, ex_ok_bind]
  -- the variable-part pass
  step with decode_variable_part.var_spec
    (libssz_types.list.SszList.Insts.LibsszDecodeSszDecode 2048#usize
      libssz_codec.U64.Insts.LibsszDecodeSszDecode) (.list Desc.uint64 2048) _ rfl
    SszListU64_2048.dec _ none s 228 _
    [228] 0 hinv3 hs (by simp) s.length (by simp) (by simp; omega) (le_refl _)
    as ⟨ q, dq, hq, hinvq ⟩
  simp only [List.getElem_cons_zero] at hq
  rcases q with w0 | e
  swap
  · obtain ⟨e', he', hm⟩ := Agrees.err_eq hq
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [he', ex_error_bind, Agrees]
    exact hm
  simp only [Agrees.ok_eq hq, ex_ok_bind, bind_ok]
  clear hq
  step with decode_variable_part.fixed_spec
    libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode
    mAD.dec_is_fixed_size _ v1 as ⟨ q, dq', hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 96#usize) rfl _ v2
    as ⟨ q, dq'', hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok, WP.spec_ok, Agrees, Except.pure, iaV, uintSeqV]

/-! ## `Attestation` -/

/-- `SszBitlist<2048>` through its decode instance, on slices no longer than `n` bytes with
`8 · n` within `usize`. -/
theorem Bitlist2048.dec (n : Nat) (hn : 8 * n ≤ Usize.max) (s' : Slice Std.U8)
    (hs' : s'.length ≤ n) :
    (libssz_types.bitlist.SszBitlist.Insts.LibsszDecodeSszDecode 2048#usize).from_ssz_bytes s'
      ⦃ r => Agrees (fun x : libssz_types.bitlist.SszBitlist 2048#usize =>
          .bits (unpackBits (bytes x.bytes.val) x.len.val)) r
        (deserialize (.bitList 2048) (bytes s'.val)) ⦄ :=
  WP.spec_mono (SszBitlist.from_ssz_bytes.spec s' (by omega)) fun _ h => h.1

/-- `Attestation` has a variable size. -/
theorem Att.dec_is_fixed_size :
    libssz_types.verif_example.Attestation.Insts.LibsszDecodeSszDecode.is_fixed_size =
      ok false := by
  simp [libssz_types.verif_example.Attestation.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_types.bitlist.SszBitlist.Insts.LibsszDecodeSszDecode.is_fixed_size]

/-- **`Attestation` decode ≡ EthLib**, for every input shorter than 2³² bytes whose bit count
`8 · len` fits in `usize`. -/
theorem Attestation.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32)
    (hs8 : 8 * s.length ≤ Usize.max) :
    libssz_types.verif_example.Attestation.Insts.LibsszDecodeSszDecode.from_ssz_bytes s
      ⦃ r => Agrees attV r (deserialize (.container attNames attFields) (bytes s.val)) ⦄ := by
  rw [attFields, eth_decode_var_ad_sig _ _ rfl (bytes s.val) (by rw [bytes_size]; exact hs)]
  simp only [bytes_size]
  unfold libssz_types.verif_example.Attestation.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  simp only [Att.dec_is_fixed_size,
    libssz_types.bitlist.SszBitlist.Insts.LibsszDecodeSszDecode.is_fixed_size,
    mAD.dec_is_fixed_size, mAD.dec_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size,
    bind_ok, ↓reduceIte, Bool.false_eq_true]
  step*
  have hF228 : fixed_part_len = 228#usize := by scalar_tac
  subst hF228
  step with new.spec s 228#usize as ⟨ r0, hr0 ⟩
  have hsl : s.val.length = s.length := rfl
  have hl := Slice.len_val s
  rw [hsl]
  rcases r0 with cd | e0
  swap
  · obtain ⟨hlt, rfl⟩ := hr0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok, hlt, ↓reduceIte, Agrees]
    have := ErrMatch.fixedPart 228#usize s.len
    rw [hl] at this
    exact this
  obtain ⟨hF, hinv0⟩ := hr0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    show ¬ (s.length < 228) by omega, ↓reduceIte]
  -- `aggregation_bits`: the first offset
  step with decode_fixed_part.first_spec
    (libssz_types.bitlist.SszBitlist.Insts.LibsszDecodeSszDecode 2048#usize) rfl
    cd s 228 0 0 hinv0 (by omega) (by omega) as ⟨ r1, d1, hr1 ⟩
  have hfp : cd.fixed_part_len.val = 228 := hinv0.2.1
  rcases r1 with o1 | e1
  swap
  · obtain ⟨hne, g, hg, rfl⟩ := hr1
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, Agrees]
    have := ErrMatch.firstOffsetAt cd.fixed_part_len g
    rw [hfp, hg] at this
    exact this
  obtain ⟨rfl, ho1, hinv1⟩ := hr1
  simp only [bind_ok]
  -- `data`: always decodes
  step with fixed_part_ok libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode
    (.container adNames adFields) Libssz.Merkle.adV 128#usize mAD.dec_is_fixed_size
    mAD.dec_fixed_size (fun s' h => mAD.dec_ok s' h)
    d1 s 228 4 [228] 0 hinv1 (by scalar_tac) as ⟨ r2, d2, v1, hr2, hv1, hinv2 ⟩
  have e1 : deserialize (.container adNames adFields) ((bytes s.val).extract 4 132) =
      .ok (Libssz.Merkle.adV v1) := hv1
  clear hv1
  simp only [hr2, bind_ok]
  -- `signature`: always decodes
  step with fixed_part_ok (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 96#usize)
    (.byteVector 96) (fun a : Std.Array Std.U8 96#usize => .bytes (bytes a.val))
    96#usize rfl rfl (fun s' h => ArrayU8N.dec_ok 96#usize (by decide) s' h)
    d2 s 228 132 [228] 0 hinv2 (by scalar_tac) as ⟨ r3, d3, v2, hr3, hv2, hinv3 ⟩
  have e2 : deserialize (.byteVector 96) ((bytes s.val).extract 132 228) =
      .ok (.bytes (bytes v2.val)) := hv2
  clear hv2
  simp only [hr3, bind_ok]
  simp only [ho1, ne_eq, not_true_eq_false, ↓reduceIte, e1, e2, ex_ok_bind]
  -- the variable-part pass
  step with decode_variable_part.var_spec_le
    (libssz_types.bitlist.SszBitlist.Insts.LibsszDecodeSszDecode 2048#usize) (.bitList 2048) _
    rfl s (Bitlist2048.dec s.length hs8) _ none 228 _
    [228] 0 hinv3 (by simp) s.length (by simp) (by simp; omega) (le_refl _)
    as ⟨ q, dq, hq, hinvq ⟩
  simp only [List.getElem_cons_zero] at hq
  rcases q with w0 | e
  swap
  · obtain ⟨e', he', hm⟩ := Agrees.err_eq hq
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [he', ex_error_bind, Agrees]
    exact hm
  simp only [Agrees.ok_eq hq, ex_ok_bind, bind_ok]
  clear hq
  step with decode_variable_part.fixed_spec
    libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode
    mAD.dec_is_fixed_size _ v1 as ⟨ q, dq', hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode 96#usize) rfl _ v2
    as ⟨ q, dq'', hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok, WP.spec_ok, Agrees, Except.pure, attV, blV]

/-- **`Attestation` decode ≡ EthLib** on a 64-bit platform, for every input shorter than 2³²
bytes. -/
theorem Attestation.from_ssz_bytes.spec64 (s : Slice Std.U8) (hs : s.length < 2 ^ 32)
    (h64 : System.Platform.numBits = 64) :
    libssz_types.verif_example.Attestation.Insts.LibsszDecodeSszDecode.from_ssz_bytes s
      ⦃ r => Agrees attV r (deserialize (.container attNames attFields) (bytes s.val)) ⦄ :=
  Attestation.from_ssz_bytes.spec s hs
    (by rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq, h64]; omega)

/-! ## `PendingAttestation` -/

/-- `deserialize` of a `PendingAttestation` in EthLib: the fixed part, the one offset, then
the fields in order. Its fixed fields always decode (`ad_deser_ok`). -/
theorem eth_decode_pa (data : Bytes) (hsz : data.size < 2 ^ 32) :
    deserialize (.container paNames paFields) data =
      if data.size < 148 then .error (.scopeTooSmall 148 data.size) else
      if readUint data 0 4 ≠ 148 then .error (.firstOffset 148 (readUint data 0 4)) else
      (do
        let a0 ← deserialize (.bitList 2048) (data.extract 148 data.size)
        let a1 ← deserialize (.container adNames adFields) (data.extract 4 132)
        let a2 ← deserialize Desc.uint64 (data.extract 132 140)
        let a3 ← deserialize Desc.uint64 (data.extract 140 148)
        return .seq [a0, a1, a2, a3]) := by
  have hfs : Desc.fieldsFixedSize paFields = none := by
    simp [paFields, Desc.fieldsFixedSize, Desc.fixedSize]
  have hlw : Desc.leadingWidth paFields = 148 := by
    simp [paFields, adFields, cpFields, Desc.leadingWidth, Desc.fixedSize, Desc.fieldsFixedSize,
      Desc.uint64, bytesPerOffset]
  conv_lhs => rw [deserialize]
  conv_lhs => rw [deserializeStruct]
  simp only [structSlots, show ¬ (data.size ≥ 2 ^ (8 * bytesPerOffset)) by
    simp [bytesPerOffset]; omega, ↓reduceIte, structBudget, hfs, hlw]
  by_cases h148 : data.size < 148
  · simp [h148]
  have hrs : readSlots paFields data 0 = .ok ([.body (readUint data 0 4),
      .inline (data.extract 4 132), .inline (data.extract 132 140),
      .inline (data.extract 140 148)], 148) := by
    simp only [paFields, adFields, cpFields, readSlots, Desc.fixedSize, Desc.fieldsFixedSize,
      Desc.uint64, bytesPerOffset, Nat.reduceAdd]
    simp [show ¬ (148 > data.size) by omega, show ¬ (140 > data.size) by omega,
      show ¬ (132 > data.size) by omega, show ¬ (4 > data.size) by omega]
  simp only [h148, ↓reduceIte, hrs, ex_ok_bind, bodyStarts, List.isEmpty_cons, Bool.not_false]
  obtain ⟨vad, had⟩ := ad_deser_ok (data.extract 4 132)
    (by simp only [Array.size_extract]; omega)
  have b2 : deserialize Desc.uint64 (data.extract 132 140) = _ :=
    deserialize_uint_ok 8 _ (by simp only [Array.size_extract]; omega)
  have b3 : deserialize Desc.uint64 (data.extract 140 148) = _ :=
    deserialize_uint_ok 8 _ (by simp only [Array.size_extract]; omega)
  simp only [paFields, checkInline, had, b2, b3, ex_ok_bind, structBodies, bodyStarts,
    List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, List.headD_cons]
  by_cases ho1 : readUint data 0 4 = 148
  swap
  · have : (readUint data 0 4 != 148) = true := by simpa using ho1
    simp only [this, ↓reduceIte, ne_eq, ho1, not_false_eq_true]
    rfl
  simp only [ho1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
  rw [offsetSpans_single]
  simp only [show ¬ (data.size < 148) by omega, ↓reduceIte, ex_ok_bind, pure, Except.pure,
    takeSlots]
  rw [show 148 + (data.size - 148) = data.size by omega]
  simp only [deserializeFields, had, b2, b3, ex_ok_bind]
  generalize deserialize (Desc.bitList 2048) (data.extract 148 data.size) = r1
  cases r1 <;> rfl

/-- `PendingAttestation` has a variable size. -/
theorem PA.dec_is_fixed_size :
    libssz_types.verif_example.PendingAttestation.Insts.LibsszDecodeSszDecode.is_fixed_size =
      ok false := by
  simp [libssz_types.verif_example.PendingAttestation.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_types.bitlist.SszBitlist.Insts.LibsszDecodeSszDecode.is_fixed_size]

/-- **`PendingAttestation` decode ≡ EthLib**, for every input shorter than 2³² bytes whose bit
count `8 · len` fits in `usize`. -/
theorem PendingAttestation.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32)
    (hs8 : 8 * s.length ≤ Usize.max) :
    libssz_types.verif_example.PendingAttestation.Insts.LibsszDecodeSszDecode.from_ssz_bytes s
      ⦃ r => Agrees paV r (deserialize (.container paNames paFields) (bytes s.val)) ⦄ := by
  rw [eth_decode_pa (bytes s.val) (by rw [bytes_size]; exact hs)]
  simp only [bytes_size]
  unfold libssz_types.verif_example.PendingAttestation.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  simp only [PA.dec_is_fixed_size,
    libssz_types.bitlist.SszBitlist.Insts.LibsszDecodeSszDecode.is_fixed_size,
    mAD.dec_is_fixed_size, mAD.dec_fixed_size,
    libssz_types.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.is_fixed_size,
    libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    bind_ok, ↓reduceIte, Bool.false_eq_true]
  step*
  have hF148 : fixed_part_len = 148#usize := by scalar_tac
  subst hF148
  step with new.spec s 148#usize as ⟨ r0, hr0 ⟩
  have hsl : s.val.length = s.length := rfl
  have hl := Slice.len_val s
  rw [hsl]
  rcases r0 with cd | e0
  swap
  · obtain ⟨hlt, rfl⟩ := hr0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok, hlt, ↓reduceIte, Agrees]
    have := ErrMatch.fixedPart 148#usize s.len
    rw [hl] at this
    exact this
  obtain ⟨hF, hinv0⟩ := hr0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    show ¬ (s.length < 148) by omega, ↓reduceIte]
  -- `aggregation_bits`: the first offset
  step with decode_fixed_part.first_spec
    (libssz_types.bitlist.SszBitlist.Insts.LibsszDecodeSszDecode 2048#usize) rfl
    cd s 148 0 0 hinv0 (by omega) (by omega) as ⟨ r1, d1, hr1 ⟩
  have hfp : cd.fixed_part_len.val = 148 := hinv0.2.1
  rcases r1 with o1 | e1
  swap
  · obtain ⟨hne, g, hg, rfl⟩ := hr1
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, Agrees]
    have := ErrMatch.firstOffsetAt cd.fixed_part_len g
    rw [hfp, hg] at this
    exact this
  obtain ⟨rfl, ho1, hinv1⟩ := hr1
  simp only [bind_ok]
  -- `data`: always decodes
  step with fixed_part_ok libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode
    (.container adNames adFields) Libssz.Merkle.adV 128#usize mAD.dec_is_fixed_size
    mAD.dec_fixed_size (fun s' h => mAD.dec_ok s' h)
    d1 s 148 4 [148] 0 hinv1 (by scalar_tac) as ⟨ r2, d2, v1, hr2, hv1, hinv2 ⟩
  have e1 : deserialize (.container adNames adFields) ((bytes s.val).extract 4 132) =
      .ok (Libssz.Merkle.adV v1) := hv1
  clear hv1
  simp only [hr2, bind_ok]
  -- `inclusion_delay`: always decodes
  step with fixed_part_ok libssz_codec.U64.Insts.LibsszDecodeSszDecode Desc.uint64
    (fun x : Std.U64 => .uint x.val) 8#usize rfl rfl (fun s' h => U64.dec_ok s' h)
    d2 s 148 132 [148] 0 hinv2 (by scalar_tac) as ⟨ r3, d3, v2, hr3, hv2, hinv3 ⟩
  have e2 : deserialize Desc.uint64 ((bytes s.val).extract 132 140) = .ok (.uint v2.val) := hv2
  clear hv2
  simp only [hr3, bind_ok]
  -- `proposer_index`: always decodes
  step with fixed_part_ok libssz_codec.U64.Insts.LibsszDecodeSszDecode Desc.uint64
    (fun x : Std.U64 => .uint x.val) 8#usize rfl rfl (fun s' h => U64.dec_ok s' h)
    d3 s 148 140 [148] 0 hinv3 (by scalar_tac) as ⟨ r4, d4, v3, hr4, hv3, hinv4 ⟩
  have e3 : deserialize Desc.uint64 ((bytes s.val).extract 140 148) = .ok (.uint v3.val) := hv3
  clear hv3
  simp only [hr4, bind_ok]
  simp only [ho1, ne_eq, not_true_eq_false, ↓reduceIte, e1, e2, e3, ex_ok_bind]
  -- the variable-part pass
  step with decode_variable_part.var_spec_le
    (libssz_types.bitlist.SszBitlist.Insts.LibsszDecodeSszDecode 2048#usize) (.bitList 2048) _
    rfl s (Bitlist2048.dec s.length hs8) _ none 148 _
    [148] 0 hinv4 (by simp) s.length (by simp) (by simp; omega) (le_refl _)
    as ⟨ q, dq, hq, hinvq ⟩
  simp only [List.getElem_cons_zero] at hq
  rcases q with w0 | e
  swap
  · obtain ⟨e', he', hm⟩ := Agrees.err_eq hq
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [he', ex_error_bind, Agrees]
    exact hm
  simp only [Agrees.ok_eq hq, ex_ok_bind, bind_ok]
  clear hq
  step with decode_variable_part.fixed_spec
    libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode
    mAD.dec_is_fixed_size _ v1 as ⟨ q, dq', hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    libssz_codec.U64.Insts.LibsszDecodeSszDecode rfl _ v2 as ⟨ q, dq'', hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok]
  step with decode_variable_part.fixed_spec
    libssz_codec.U64.Insts.LibsszDecodeSszDecode rfl _ v3 as ⟨ q, dq''', hq, hdq ⟩
  subst hq hdq
  simp only [bind_ok, WP.spec_ok, Agrees, Except.pure, paV, blV]

/-- **`PendingAttestation` decode ≡ EthLib** on a 64-bit platform, for every input shorter
than 2³² bytes. -/
theorem PendingAttestation.from_ssz_bytes.spec64 (s : Slice Std.U8) (hs : s.length < 2 ^ 32)
    (h64 : System.Platform.numBits = 64) :
    libssz_types.verif_example.PendingAttestation.Insts.LibsszDecodeSszDecode.from_ssz_bytes s
      ⦃ r => Agrees paV r (deserialize (.container paNames paFields) (bytes s.val)) ⦄ :=
  PendingAttestation.from_ssz_bytes.spec s hs
    (by rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq, h64]; omega)

/-! ## `AttesterSlashing` -/

/-- `deserialize` in EthLib of a container of two variable-size fields: the two offsets, then
both bodies. -/
theorem eth_decode_two_var (names : List String) (d0 d1 : Desc) (hd0 : d0.fixedSize = none)
    (hd1 : d1.fixedSize = none) (data : Bytes) (hsz : data.size < 2 ^ 32) :
    deserialize (.container names [d0, d1]) data =
      if data.size < 8 then .error (.scopeTooSmall 8 data.size) else
      if readUint data 0 4 ≠ 8 then .error (.firstOffset 8 (readUint data 0 4)) else
      if readUint data 4 4 < 8 then .error .offsetUnordered else
      if data.size < readUint data 4 4 then .error .offsetPastScope else
      (do
        let a0 ← deserialize d0 (data.extract 8 (readUint data 4 4))
        let a1 ← deserialize d1 (data.extract (readUint data 4 4) data.size)
        return .seq [a0, a1]) := by
  have hfs : Desc.fieldsFixedSize [d0, d1] = none := by
    simp [Desc.fieldsFixedSize, hd0]
  have hlw : Desc.leadingWidth [d0, d1] = 8 := by
    simp [Desc.leadingWidth, hd0, hd1, bytesPerOffset]
  conv_lhs => rw [deserialize]
  conv_lhs => rw [deserializeStruct]
  simp only [structSlots, show ¬ (data.size ≥ 2 ^ (8 * bytesPerOffset)) by
    simp [bytesPerOffset]; omega, ↓reduceIte, structBudget, hfs, hlw]
  by_cases h8 : data.size < 8
  · simp [h8]
  have hrs : readSlots [d0, d1] data 0 =
      .ok ([.body (readUint data 0 4), .body (readUint data 4 4)], 8) := by
    simp only [readSlots, hd0, hd1, bytesPerOffset, Nat.reduceAdd]
    simp [show ¬ (8 > data.size) by omega, show ¬ (4 > data.size) by omega]
  simp only [h8, ↓reduceIte, hrs, ex_ok_bind, bodyStarts, List.isEmpty_cons, Bool.not_false]
  simp only [checkInline, ex_ok_bind, structBodies, bodyStarts, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, List.headD_cons]
  by_cases ho1 : readUint data 0 4 = 8
  swap
  · have : (readUint data 0 4 != 8) = true := by simpa using ho1
    simp only [this, ↓reduceIte, ne_eq, ho1, not_false_eq_true]
    rfl
  simp only [ho1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
  rw [offsetSpans_cons_cons, offsetSpans_single]
  by_cases ho2 : readUint data 4 4 < 8
  · simp [ho2]
  by_cases ho3 : data.size < readUint data 4 4
  · simp [ho2, ho3]
  simp only [ho2, ho3, ↓reduceIte, ex_ok_bind, pure, Except.pure, takeSlots]
  rw [show 8 + (readUint data 4 4 - 8) = readUint data 4 4 by omega,
    show readUint data 4 4 + (data.size - readUint data 4 4) = data.size by omega]
  simp only [deserializeFields, ex_ok_bind]
  generalize deserialize d0 (data.extract 8 (readUint data 4 4)) = r1
  generalize deserialize d1 (data.extract (readUint data 4 4) data.size) = r2
  cases r1 <;> cases r2 <;> rfl

/-- `AttesterSlashing` has a variable size. -/
theorem AS.dec_is_fixed_size :
    libssz_types.verif_example.AttesterSlashing.Insts.LibsszDecodeSszDecode.is_fixed_size =
      ok false := by
  simp [libssz_types.verif_example.AttesterSlashing.Insts.LibsszDecodeSszDecode.is_fixed_size,
    IA.dec_is_fixed_size]

/-- `IndexedAttestation` through its decode instance, in the form `var_spec` takes. -/
theorem IA.dec (s' : Slice Std.U8) (hs' : s'.length < 2 ^ 32) :
    (libssz_types.verif_example.IndexedAttestation.Insts.LibsszDecodeSszDecode).from_ssz_bytes s'
      ⦃ r => Agrees iaV r (deserialize (.container iaNames iaFields) (bytes s'.val)) ⦄ :=
  IndexedAttestation.from_ssz_bytes.spec s' hs'

/-- **`AttesterSlashing` decode ≡ EthLib**, for every input shorter than 2³² bytes. -/
theorem AttesterSlashing.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.verif_example.AttesterSlashing.Insts.LibsszDecodeSszDecode.from_ssz_bytes s
      ⦃ r => Agrees asV r (deserialize (.container asNames asFields) (bytes s.val)) ⦄ := by
  rw [asFields, eth_decode_two_var _ _ _ rfl rfl (bytes s.val) (by rw [bytes_size]; exact hs)]
  simp only [bytes_size]
  unfold libssz_types.verif_example.AttesterSlashing.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  simp only [AS.dec_is_fixed_size, IA.dec_is_fixed_size, bind_ok, ↓reduceIte, Bool.false_eq_true]
  step*
  have hF8 : fixed_part_len = 8#usize := by scalar_tac
  subst hF8
  step with new.spec s 8#usize as ⟨ r0, hr0 ⟩
  have hsl : s.val.length = s.length := rfl
  have hl := Slice.len_val s
  rw [hsl]
  rcases r0 with cd | e0
  swap
  · obtain ⟨hlt, rfl⟩ := hr0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok, hlt, ↓reduceIte, Agrees]
    have := ErrMatch.fixedPart 8#usize s.len
    rw [hl] at this
    exact this
  obtain ⟨hF, hinv0⟩ := hr0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    show ¬ (s.length < 8) by omega, ↓reduceIte]
  -- `attestation_1`: the first offset
  step with decode_fixed_part.first_spec
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszDecodeSszDecode IA.dec_is_fixed_size
    cd s 8 0 0 hinv0 (by omega) (by omega) as ⟨ r1, d1, hr1 ⟩
  have hfp : cd.fixed_part_len.val = 8 := hinv0.2.1
  rcases r1 with o1 | e1
  swap
  · obtain ⟨hne, g, hg, rfl⟩ := hr1
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, Agrees]
    have := ErrMatch.firstOffsetAt cd.fixed_part_len g
    rw [hfp, hg] at this
    exact this
  obtain ⟨rfl, ho1, hinv1⟩ := hr1
  simp only [bind_ok]
  -- `attestation_2`: the second offset
  step with decode_fixed_part.next_spec
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszDecodeSszDecode IA.dec_is_fixed_size
    d1 s 8 4 [8] 0 hinv1 (by simp) (by omega) (by simp; scalar_tac) as ⟨ r2, d2, hr2 ⟩
  simp only [List.getLast_singleton] at hr2
  rcases r2 with o2 | e2
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [ho1, ne_eq, not_true_eq_false, ↓reduceIte]
    rcases hr2 with ⟨hlt, rfl⟩ | ⟨hge, hgt, a', b', rfl⟩
    · simp only [hlt, ↓reduceIte, Agrees]
      exact ErrMatch.offsetTable _ _ (Or.inl rfl) (Or.inl rfl)
    · simp only [show ¬ (readUint (bytes s.val) 4 4 < 8) by omega, hgt, ↓reduceIte, Agrees]
      exact ErrMatch.offsetTable _ _ (Or.inr ⟨_, _, rfl⟩) (Or.inr rfl)
  obtain ⟨rfl, hmono2, hle2, hinv2⟩ := hr2
  simp only [bind_ok]
  simp only [ho1, ne_eq, not_true_eq_false, ↓reduceIte,
    show ¬ (readUint (bytes s.val) 4 4 < 8) by omega,
    show ¬ (s.length < readUint (bytes s.val) 4 4) by omega]
  -- `attestation_1`: the body between the two offsets
  step with decode_variable_part.var_spec
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszDecodeSszDecode
    (.container iaNames iaFields) _ IA.dec_is_fixed_size IA.dec _ none s 8 _
    [8, readUint (bytes s.val) 4 4] 0 hinv2 hs (by simp)
    (readUint (bytes s.val) 4 4) (by simp) (by simp; omega) (by omega)
    as ⟨ q, dq, hq, hinvq ⟩
  simp only [List.getElem_cons_zero] at hq
  rcases q with w0 | e
  swap
  · obtain ⟨e', he', hm⟩ := Agrees.err_eq hq
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [he', ex_error_bind, Agrees]
    exact hm
  simp only [Agrees.ok_eq hq, ex_ok_bind, bind_ok]
  clear hq
  -- `attestation_2`: the body from the second offset to the end
  step with decode_variable_part.var_spec
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszDecodeSszDecode
    (.container iaNames iaFields) _ IA.dec_is_fixed_size IA.dec _ none s 8 _
    [8, readUint (bytes s.val) 4 4] 1 hinvq hs (by simp)
    s.length (by simp) (by simp; omega) (le_refl _)
    as ⟨ q, dq', hq, _ ⟩
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hq
  rcases q with w1 | e
  swap
  · obtain ⟨e', he', hm⟩ := Agrees.err_eq hq
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    simp only [he', ex_error_bind, Agrees]
    exact hm
  simp only [Agrees.ok_eq hq, ex_ok_bind, bind_ok, WP.spec_ok, Agrees, Except.pure, asV]

end Libssz.SszTypes
