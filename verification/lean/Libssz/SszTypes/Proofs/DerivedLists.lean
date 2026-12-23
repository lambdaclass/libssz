module
public import Libssz.SszTypes.Proofs.PayloadCodec
public import Libssz.SszTypes.Proofs.AttDecode
public import Libssz.SszTypes.Proofs.Progressive
public import Libssz.Proofs.Vectors
@[expose] public section

/-!
# Decode of `SszList`, `SszVector` and `ProgressiveList` of the derived containers

The derived `SszDecode` of a fixed-size container overrides `ssz_decode_fixed_vec`, the decode of
a slice of items: it decodes the fields of each chunk inline, in a loop of its own.
`derived_decode_fixed_vec.spec` (`Libssz/Proofs/DerivedDecode.lean`) proves the method once;
each container here gives one turn of its loop (`decode_step`), with the `loop_chunk`,
`loop_field` and `loop_push` tactics. The decode of a list of the container follows
(`decode_fixed_list.spec`), and then `from_ssz_bytes` of `SszList`, `SszVector` (for `0 < N`)
and `ProgressiveList` of it.

The containers are the fixed-size ones that derive `SszDecode`, except `Deposit` (see the
README): `Checkpoint`, `Fork`, `BeaconBlockHeader`, `Validator` and `AttestationData` of the
codec, `Checkpoint` and `AttestationData` of the tree, `DepositData` and `Withdrawal` of the
types. The decodes are
exact (`Agrees` with `ErrMatch`), for every input shorter than 2³² bytes.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Ssz
open Libssz.Proofs
open Libssz.StdModel (chunk)

namespace Libssz.Proofs

/-! ## The containers of the codec -/

/-- The codec's `Checkpoint` takes 40 bytes. -/
theorem Checkpoint.dec_fixed_size :
    libssz_codec.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode.fixed_size =
      ok 40#usize := by
  apply ok_of_spec
  apply WP.spec_mono Checkpoint.fixed_size.spec
  intro n hn
  exact UScalar.eq_of_val_eq hn

open libssz_codec.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode in
/-- One turn of the loop of `ssz_decode_fixed_vec` of the codec's `Checkpoint`: the fields of the
chunk decode as EthLib decodes them. -/
theorem Checkpoint.decode_step :
    DecodeStep (.container cpNames cpFields) cpToV 40#usize
      ssz_decode_fixed_vec_loop0 := by
  intro s count result i P hlt hend hrl hok herr
  loop_chunk ssz_decode_fixed_vec_loop0, 40, [8, 32], cpFields
  simp only [libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok]
  loop_field s1 r1 hr1 := rem, 8#usize from (List.drop_zero (l := rem.val)).symm using U64.dec
  loop_field s2 r2 hr2 := r1, 32#usize from hr1 using ArrayU8N.from_ssz_bytes.spec 32#usize
  loop_push

open libssz_codec.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode in
/-- **`ssz_decode_fixed_vec` of the codec's `Checkpoint`** on a whole number of items: each
40-byte chunk decodes as EthLib decodes it. -/
theorem Checkpoint.ssz_decode_fixed_vec.spec (s : Slice Std.U8) (hm : s.length % 40 = 0) :
    ssz_decode_fixed_vec s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_codec.verif_example.Checkpoint =>
          .seq (v.val.map cpToV)) r
        (Value.seq <$> deserializeEach (.container cpNames cpFields)
          ((List.range (s.length / 40)).map (fun j => bytes (chunk 40 s.val j)))) ⦄ :=
  derived_decode_fixed_vec.spec _ cpToV 40#usize (by decide) _ _
    Checkpoint.is_fixed_size Checkpoint.dec_fixed_size
    ssz_decode_fixed_vec_loop0 ssz_decode_fixed_vec_loop1
    ssz_decode_fixed_vec_loop2 Checkpoint.decode_step
    (fun _ _ _ _ h => by
      rw [ssz_decode_fixed_vec_loop0]; simp [show ¬ _ < _ from Nat.not_lt.mpr h])
    ssz_decode_fixed_vec (fun _ => by rw [ssz_decode_fixed_vec]; rfl) s hm

/-- **`decode_list_with_max` of the codec's `Checkpoint`**: it agrees with EthLib's `List` of
`max` items. -/
theorem Checkpoint.decode_list.spec (s : Slice Std.U8) (max : Std.Usize)
    (hs : s.length < 2 ^ 32) :
    libssz_codec.decode.decode_list_with_max
      libssz_codec.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_codec.verif_example.Checkpoint =>
          .seq (v.val.map cpToV)) r
        (deserialize (.list (.container cpNames cpFields) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list.spec _ _ cpToV 40#usize rfl Checkpoint.is_fixed_size
    Checkpoint.dec_fixed_size (by decide)
    (fun s hm => Checkpoint.ssz_decode_fixed_vec.spec s hm) s max hs

/-- The codec's `Fork` takes 16 bytes. -/
theorem Fork.dec_fixed_size :
    libssz_codec.verif_example.Fork.Insts.LibsszDecodeSszDecode.fixed_size =
      ok 16#usize := by
  apply ok_of_spec
  apply WP.spec_mono Fork.fixed_size.spec
  intro n hn
  exact UScalar.eq_of_val_eq hn

open libssz_codec.verif_example.Fork.Insts.LibsszDecodeSszDecode in
/-- One turn of the loop of `ssz_decode_fixed_vec` of the codec's `Fork`: the fields of the
chunk decode as EthLib decodes them. -/
theorem Fork.decode_step :
    DecodeStep (.container forkNames forkFields) forkToV 16#usize
      ssz_decode_fixed_vec_loop0 := by
  intro s count result i P hlt hend hrl hok herr
  loop_chunk ssz_decode_fixed_vec_loop0, 16, [4, 4, 8], forkFields
  simp only [libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok]
  loop_field s1 r1 hr1 := rem, 4#usize from (List.drop_zero (l := rem.val)).symm
    using ArrayU8N.from_ssz_bytes.spec 4#usize
  loop_field s2 r2 hr2 := r1, 4#usize from hr1 using ArrayU8N.from_ssz_bytes.spec 4#usize
  loop_field s3 r3 hr3 := r2, 8#usize from hr2 using U64.dec
  loop_push

open libssz_codec.verif_example.Fork.Insts.LibsszDecodeSszDecode in
/-- **`ssz_decode_fixed_vec` of the codec's `Fork`** on a whole number of items: each
16-byte chunk decodes as EthLib decodes it. -/
theorem Fork.ssz_decode_fixed_vec.spec (s : Slice Std.U8) (hm : s.length % 16 = 0) :
    ssz_decode_fixed_vec s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_codec.verif_example.Fork =>
          .seq (v.val.map forkToV)) r
        (Value.seq <$> deserializeEach (.container forkNames forkFields)
          ((List.range (s.length / 16)).map (fun j => bytes (chunk 16 s.val j)))) ⦄ :=
  derived_decode_fixed_vec.spec _ forkToV 16#usize (by decide) _ _
    Fork.is_fixed_size Fork.dec_fixed_size
    ssz_decode_fixed_vec_loop0 ssz_decode_fixed_vec_loop1
    ssz_decode_fixed_vec_loop2 Fork.decode_step
    (fun _ _ _ _ h => by
      rw [ssz_decode_fixed_vec_loop0]; simp [show ¬ _ < _ from Nat.not_lt.mpr h])
    ssz_decode_fixed_vec (fun _ => by rw [ssz_decode_fixed_vec]; rfl) s hm

/-- **`decode_list_with_max` of the codec's `Fork`**: it agrees with EthLib's `List` of
`max` items. -/
theorem Fork.decode_list.spec (s : Slice Std.U8) (max : Std.Usize)
    (hs : s.length < 2 ^ 32) :
    libssz_codec.decode.decode_list_with_max
      libssz_codec.verif_example.Fork.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_codec.verif_example.Fork =>
          .seq (v.val.map forkToV)) r
        (deserialize (.list (.container forkNames forkFields) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list.spec _ _ forkToV 16#usize rfl Fork.is_fixed_size
    Fork.dec_fixed_size (by decide)
    (fun s hm => Fork.ssz_decode_fixed_vec.spec s hm) s max hs

/-- The codec's `BeaconBlockHeader` takes 112 bytes. -/
theorem BeaconBlockHeader.dec_fixed_size :
    libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszDecodeSszDecode.fixed_size =
      ok 112#usize := by
  apply ok_of_spec
  apply WP.spec_mono BeaconBlockHeader.fixed_size.spec
  intro n hn
  exact UScalar.eq_of_val_eq hn

open libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszDecodeSszDecode in
/-- One turn of the loop of `ssz_decode_fixed_vec` of the codec's `BeaconBlockHeader`: the fields of
the chunk decode as EthLib decodes them. -/
theorem BeaconBlockHeader.decode_step :
    DecodeStep (.container bbhNames bbhFields) bbhToV 112#usize
      ssz_decode_fixed_vec_loop0 := by
  intro s count result i P hlt hend hrl hok herr
  loop_chunk ssz_decode_fixed_vec_loop0, 112, [8, 8, 32, 32, 32], bbhFields
  simp only [libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok]
  loop_field s1 r1 hr1 := rem, 8#usize from (List.drop_zero (l := rem.val)).symm using U64.dec
  loop_field s2 r2 hr2 := r1, 8#usize from hr1 using U64.dec
  loop_field s3 r3 hr3 := r2, 32#usize from hr2 using ArrayU8N.from_ssz_bytes.spec 32#usize
  loop_field s4 r4 hr4 := r3, 32#usize from hr3 using ArrayU8N.from_ssz_bytes.spec 32#usize
  loop_field s5 r5 hr5 := r4, 32#usize from hr4 using ArrayU8N.from_ssz_bytes.spec 32#usize
  loop_push

open libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszDecodeSszDecode in
/-- **`ssz_decode_fixed_vec` of the codec's `BeaconBlockHeader`** on a whole number of items: each
112-byte chunk decodes as EthLib decodes it. -/
theorem BeaconBlockHeader.ssz_decode_fixed_vec.spec (s : Slice Std.U8) (hm : s.length % 112 = 0) :
    ssz_decode_fixed_vec s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_codec.verif_example.BeaconBlockHeader =>
          .seq (v.val.map bbhToV)) r
        (Value.seq <$> deserializeEach (.container bbhNames bbhFields)
          ((List.range (s.length / 112)).map (fun j => bytes (chunk 112 s.val j)))) ⦄ :=
  derived_decode_fixed_vec.spec _ bbhToV 112#usize (by decide) _ _
    BeaconBlockHeader.is_fixed_size BeaconBlockHeader.dec_fixed_size
    ssz_decode_fixed_vec_loop0 ssz_decode_fixed_vec_loop1
    ssz_decode_fixed_vec_loop2 BeaconBlockHeader.decode_step
    (fun _ _ _ _ h => by
      rw [ssz_decode_fixed_vec_loop0]; simp [show ¬ _ < _ from Nat.not_lt.mpr h])
    ssz_decode_fixed_vec (fun _ => by rw [ssz_decode_fixed_vec]; rfl) s hm

/-- **`decode_list_with_max` of the codec's `BeaconBlockHeader`**: it agrees with EthLib's `List` of
`max` items. -/
theorem BeaconBlockHeader.decode_list.spec (s : Slice Std.U8) (max : Std.Usize)
    (hs : s.length < 2 ^ 32) :
    libssz_codec.decode.decode_list_with_max
      libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_codec.verif_example.BeaconBlockHeader =>
          .seq (v.val.map bbhToV)) r
        (deserialize (.list (.container bbhNames bbhFields) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list.spec _ _ bbhToV 112#usize rfl BeaconBlockHeader.is_fixed_size
    BeaconBlockHeader.dec_fixed_size (by decide)
    (fun s hm => BeaconBlockHeader.ssz_decode_fixed_vec.spec s hm) s max hs

/-- The codec's `Validator` takes 121 bytes. -/
theorem Validator.dec_fixed_size :
    libssz_codec.verif_example.Validator.Insts.LibsszDecodeSszDecode.fixed_size =
      ok 121#usize := by
  apply ok_of_spec
  apply WP.spec_mono Validator.fixed_size.spec
  intro n hn
  exact UScalar.eq_of_val_eq hn

open libssz_codec.verif_example.Validator.Insts.LibsszDecodeSszDecode in
/-- One turn of the loop of `ssz_decode_fixed_vec` of the codec's `Validator`: the fields of the
chunk decode as EthLib decodes them. -/
theorem Validator.decode_step :
    DecodeStep (.container valNames valFields) valToV 121#usize
      ssz_decode_fixed_vec_loop0 := by
  intro s count result i P hlt hend hrl hok herr
  loop_chunk ssz_decode_fixed_vec_loop0, 121, [48, 32, 8, 1, 8, 8, 8, 8], valFields
  simp only [libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.Bool.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok]
  loop_field s1 r1 hr1 := rem, 48#usize from (List.drop_zero (l := rem.val)).symm
    using ArrayU8N.from_ssz_bytes.spec 48#usize
  loop_field s2 r2 hr2 := r1, 32#usize from hr1 using ArrayU8N.from_ssz_bytes.spec 32#usize
  loop_field s3 r3 hr3 := r2, 8#usize from hr2 using U64.dec
  loop_field s4 r4 hr4 := r3, 1#usize from hr3 using Bool.dec
  loop_field s5 r5 hr5 := r4, 8#usize from hr4 using U64.dec
  loop_field s6 r6 hr6 := r5, 8#usize from hr5 using U64.dec
  loop_field s7 r7 hr7 := r6, 8#usize from hr6 using U64.dec
  loop_field s8 r8 hr8 := r7, 8#usize from hr7 using U64.dec
  loop_push

open libssz_codec.verif_example.Validator.Insts.LibsszDecodeSszDecode in
/-- **`ssz_decode_fixed_vec` of the codec's `Validator`** on a whole number of items: each
121-byte chunk decodes as EthLib decodes it. -/
theorem Validator.ssz_decode_fixed_vec.spec (s : Slice Std.U8) (hm : s.length % 121 = 0) :
    ssz_decode_fixed_vec s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_codec.verif_example.Validator =>
          .seq (v.val.map valToV)) r
        (Value.seq <$> deserializeEach (.container valNames valFields)
          ((List.range (s.length / 121)).map (fun j => bytes (chunk 121 s.val j)))) ⦄ :=
  derived_decode_fixed_vec.spec _ valToV 121#usize (by decide) _ _
    Validator.is_fixed_size Validator.dec_fixed_size
    ssz_decode_fixed_vec_loop0 ssz_decode_fixed_vec_loop1
    ssz_decode_fixed_vec_loop2 Validator.decode_step
    (fun _ _ _ _ h => by
      rw [ssz_decode_fixed_vec_loop0]; simp [show ¬ _ < _ from Nat.not_lt.mpr h])
    ssz_decode_fixed_vec (fun _ => by rw [ssz_decode_fixed_vec]; rfl) s hm

/-- **`decode_list_with_max` of the codec's `Validator`**: it agrees with EthLib's `List` of
`max` items. -/
theorem Validator.decode_list.spec (s : Slice Std.U8) (max : Std.Usize)
    (hs : s.length < 2 ^ 32) :
    libssz_codec.decode.decode_list_with_max
      libssz_codec.verif_example.Validator.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_codec.verif_example.Validator =>
          .seq (v.val.map valToV)) r
        (deserialize (.list (.container valNames valFields) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list.spec _ _ valToV 121#usize rfl Validator.is_fixed_size
    Validator.dec_fixed_size (by decide)
    (fun s hm => Validator.ssz_decode_fixed_vec.spec s hm) s max hs

/-- The codec's `AttestationData` takes 128 bytes. -/
theorem AttestationData.dec_fixed_size :
    libssz_codec.verif_example.AttestationData.Insts.LibsszDecodeSszDecode.fixed_size =
      ok 128#usize := by
  apply ok_of_spec
  apply WP.spec_mono AttestationData.fixed_size.spec
  intro n hn
  exact UScalar.eq_of_val_eq hn

open libssz_codec.verif_example.AttestationData.Insts.LibsszDecodeSszDecode in
/-- One turn of the loop of `ssz_decode_fixed_vec` of the codec's `AttestationData`: the fields of
the chunk decode as EthLib decodes them. -/
theorem AttestationData.decode_step :
    DecodeStep (.container adNames adFields) adToV 128#usize
      ssz_decode_fixed_vec_loop0 := by
  intro s count result i P hlt hend hrl hok herr
  loop_chunk ssz_decode_fixed_vec_loop0, 128, [8, 8, 32, 40, 40], adFields
  simp only [Checkpoint.dec_fixed_size, libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok]
  loop_field s1 r1 hr1 := rem, 8#usize from (List.drop_zero (l := rem.val)).symm using U64.dec
  loop_field s2 r2 hr2 := r1, 8#usize from hr1 using U64.dec
  loop_field s3 r3 hr3 := r2, 32#usize from hr2 using ArrayU8N.from_ssz_bytes.spec 32#usize
  loop_field s4 r4 hr4 := r3, 40#usize from hr3 using Checkpoint.from_ssz_bytes.spec
  loop_field s5 r5 hr5 := r4, 40#usize from hr4 using Checkpoint.from_ssz_bytes.spec
  loop_push

open libssz_codec.verif_example.AttestationData.Insts.LibsszDecodeSszDecode in
/-- **`ssz_decode_fixed_vec` of the codec's `AttestationData`** on a whole number of items: each
128-byte chunk decodes as EthLib decodes it. -/
theorem AttestationData.ssz_decode_fixed_vec.spec (s : Slice Std.U8) (hm : s.length % 128 = 0) :
    ssz_decode_fixed_vec s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_codec.verif_example.AttestationData =>
          .seq (v.val.map adToV)) r
        (Value.seq <$> deserializeEach (.container adNames adFields)
          ((List.range (s.length / 128)).map (fun j => bytes (chunk 128 s.val j)))) ⦄ :=
  derived_decode_fixed_vec.spec _ adToV 128#usize (by decide) _ _
    AttestationData.is_fixed_size AttestationData.dec_fixed_size
    ssz_decode_fixed_vec_loop0 ssz_decode_fixed_vec_loop1
    ssz_decode_fixed_vec_loop2 AttestationData.decode_step
    (fun _ _ _ _ h => by
      rw [ssz_decode_fixed_vec_loop0]; simp [show ¬ _ < _ from Nat.not_lt.mpr h])
    ssz_decode_fixed_vec (fun _ => by rw [ssz_decode_fixed_vec]; rfl) s hm

/-- **`decode_list_with_max` of the codec's `AttestationData`**: it agrees with EthLib's `List` of
`max` items. -/
theorem AttestationData.decode_list.spec (s : Slice Std.U8) (max : Std.Usize)
    (hs : s.length < 2 ^ 32) :
    libssz_codec.decode.decode_list_with_max
      libssz_codec.verif_example.AttestationData.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_codec.verif_example.AttestationData =>
          .seq (v.val.map adToV)) r
        (deserialize (.list (.container adNames adFields) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list.spec _ _ adToV 128#usize rfl AttestationData.is_fixed_size
    AttestationData.dec_fixed_size (by decide)
    (fun s hm => AttestationData.ssz_decode_fixed_vec.spec s hm) s max hs

end Libssz.Proofs

namespace Libssz.SszTypes

/-! ## The containers of the tree and of the types -/

open libssz_merkle.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode in
/-- One turn of the loop of `ssz_decode_fixed_vec` of the tree's `Checkpoint`: the fields of the
chunk decode as EthLib decodes them. -/
theorem mCheckpoint.decode_step :
    DecodeStep (.container cpNames cpFields) Libssz.Merkle.cpV 40#usize
      ssz_decode_fixed_vec_loop0 := by
  intro s count result i P hlt hend hrl hok herr
  loop_chunk ssz_decode_fixed_vec_loop0, 40, [8, 32], cpFields
  simp only [libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok]
  loop_field s1 r1 hr1 := rem, 8#usize from (List.drop_zero (l := rem.val)).symm using U64.dec
  loop_field s2 r2 hr2 := r1, 32#usize from hr1 using ArrayU8N.from_ssz_bytes.spec 32#usize
  loop_push

open libssz_merkle.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode in
/-- **`ssz_decode_fixed_vec` of the tree's `Checkpoint`** on a whole number of items: each
40-byte chunk decodes as EthLib decodes it. -/
theorem mCheckpoint.ssz_decode_fixed_vec.spec (s : Slice Std.U8) (hm : s.length % 40 = 0) :
    ssz_decode_fixed_vec s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_merkle.verif_example.Checkpoint =>
          .seq (v.val.map Libssz.Merkle.cpV)) r
        (Value.seq <$> deserializeEach (.container cpNames cpFields)
          ((List.range (s.length / 40)).map (fun j => bytes (chunk 40 s.val j)))) ⦄ :=
  derived_decode_fixed_vec.spec _ Libssz.Merkle.cpV 40#usize (by decide) _ _
    mCheckpoint.dec_is_fixed_size mCheckpoint.dec_fixed_size
    ssz_decode_fixed_vec_loop0 ssz_decode_fixed_vec_loop1
    ssz_decode_fixed_vec_loop2 mCheckpoint.decode_step
    (fun _ _ _ _ h => by
      rw [ssz_decode_fixed_vec_loop0]; simp [show ¬ _ < _ from Nat.not_lt.mpr h])
    ssz_decode_fixed_vec (fun _ => by rw [ssz_decode_fixed_vec]; rfl) s hm

/-- **`decode_list_with_max` of the tree's `Checkpoint`**: it agrees with EthLib's `List` of
`max` items. -/
theorem mCheckpoint.decode_list.spec (s : Slice Std.U8) (max : Std.Usize)
    (hs : s.length < 2 ^ 32) :
    libssz_codec.decode.decode_list_with_max
      libssz_merkle.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_merkle.verif_example.Checkpoint =>
          .seq (v.val.map Libssz.Merkle.cpV)) r
        (deserialize (.list (.container cpNames cpFields) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list.spec _ _ Libssz.Merkle.cpV 40#usize rfl mCheckpoint.dec_is_fixed_size
    mCheckpoint.dec_fixed_size (by decide)
    (fun s hm => mCheckpoint.ssz_decode_fixed_vec.spec s hm) s max hs

open libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode in
/-- One turn of the loop of `ssz_decode_fixed_vec` of the tree's `AttestationData`: the fields of
the chunk decode as EthLib decodes them. -/
theorem mAD.decode_step :
    DecodeStep (.container adNames adFields) Libssz.Merkle.adV 128#usize
      ssz_decode_fixed_vec_loop0 := by
  intro s count result i P hlt hend hrl hok herr
  loop_chunk ssz_decode_fixed_vec_loop0, 128, [8, 8, 32, 40, 40], adFields
  simp only [mCheckpoint.dec_fixed_size, libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok]
  loop_field s1 r1 hr1 := rem, 8#usize from (List.drop_zero (l := rem.val)).symm using U64.dec
  loop_field s2 r2 hr2 := r1, 8#usize from hr1 using U64.dec
  loop_field s3 r3 hr3 := r2, 32#usize from hr2 using ArrayU8N.from_ssz_bytes.spec 32#usize
  loop_field s4 r4 hr4 := r3, 40#usize from hr3 using mCheckpoint.from_ssz_bytes.spec
  loop_field s5 r5 hr5 := r4, 40#usize from hr4 using mCheckpoint.from_ssz_bytes.spec
  loop_push

open libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode in
/-- **`ssz_decode_fixed_vec` of the tree's `AttestationData`** on a whole number of items: each
128-byte chunk decodes as EthLib decodes it. -/
theorem mAD.ssz_decode_fixed_vec.spec (s : Slice Std.U8) (hm : s.length % 128 = 0) :
    ssz_decode_fixed_vec s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_merkle.verif_example.AttestationData =>
          .seq (v.val.map Libssz.Merkle.adV)) r
        (Value.seq <$> deserializeEach (.container adNames adFields)
          ((List.range (s.length / 128)).map (fun j => bytes (chunk 128 s.val j)))) ⦄ :=
  derived_decode_fixed_vec.spec _ Libssz.Merkle.adV 128#usize (by decide) _ _
    mAD.dec_is_fixed_size mAD.dec_fixed_size
    ssz_decode_fixed_vec_loop0 ssz_decode_fixed_vec_loop1
    ssz_decode_fixed_vec_loop2 mAD.decode_step
    (fun _ _ _ _ h => by
      rw [ssz_decode_fixed_vec_loop0]; simp [show ¬ _ < _ from Nat.not_lt.mpr h])
    ssz_decode_fixed_vec (fun _ => by rw [ssz_decode_fixed_vec]; rfl) s hm

/-- **`decode_list_with_max` of the tree's `AttestationData`**: it agrees with EthLib's `List` of
`max` items. -/
theorem mAD.decode_list.spec (s : Slice Std.U8) (max : Std.Usize)
    (hs : s.length < 2 ^ 32) :
    libssz_codec.decode.decode_list_with_max
      libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_merkle.verif_example.AttestationData =>
          .seq (v.val.map Libssz.Merkle.adV)) r
        (deserialize (.list (.container adNames adFields) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list.spec _ _ Libssz.Merkle.adV 128#usize rfl mAD.dec_is_fixed_size
    mAD.dec_fixed_size (by decide)
    (fun s hm => mAD.ssz_decode_fixed_vec.spec s hm) s max hs

open libssz_types.verif_example.DepositData.Insts.LibsszDecodeSszDecode in
/-- One turn of the loop of `ssz_decode_fixed_vec` of `DepositData`: the fields of the
chunk decode as EthLib decodes them. -/
theorem DepositData.decode_step :
    DecodeStep (.container ddNames ddFields) ddV 184#usize
      ssz_decode_fixed_vec_loop0 := by
  intro s count result i P hlt hend hrl hok herr
  loop_chunk ssz_decode_fixed_vec_loop0, 184, [48, 32, 8, 96], ddFields
  simp only [libssz_codec.U64.Insts.LibsszDecodeSszDecode.fixed_size,
    libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode.fixed_size, bind_ok]
  loop_field s1 r1 hr1 := rem, 48#usize from (List.drop_zero (l := rem.val)).symm
    using ArrayU8N.from_ssz_bytes.spec 48#usize
  loop_field s2 r2 hr2 := r1, 32#usize from hr1 using ArrayU8N.from_ssz_bytes.spec 32#usize
  loop_field s3 r3 hr3 := r2, 8#usize from hr2 using U64.dec
  loop_field s4 r4 hr4 := r3, 96#usize from hr3 using ArrayU8N.from_ssz_bytes.spec 96#usize
  loop_push

open libssz_types.verif_example.DepositData.Insts.LibsszDecodeSszDecode in
/-- **`ssz_decode_fixed_vec` of `DepositData`** on a whole number of items: each
184-byte chunk decodes as EthLib decodes it. -/
theorem DepositData.ssz_decode_fixed_vec.spec (s : Slice Std.U8) (hm : s.length % 184 = 0) :
    ssz_decode_fixed_vec s ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_types.verif_example.DepositData =>
          .seq (v.val.map ddV)) r
        (Value.seq <$> deserializeEach (.container ddNames ddFields)
          ((List.range (s.length / 184)).map (fun j => bytes (chunk 184 s.val j)))) ⦄ :=
  derived_decode_fixed_vec.spec _ ddV 184#usize (by decide) _ _
    DepositData.dec_is_fixed_size DepositData.dec_fixed_size
    ssz_decode_fixed_vec_loop0 ssz_decode_fixed_vec_loop1
    ssz_decode_fixed_vec_loop2 DepositData.decode_step
    (fun _ _ _ _ h => by
      rw [ssz_decode_fixed_vec_loop0]; simp [show ¬ _ < _ from Nat.not_lt.mpr h])
    ssz_decode_fixed_vec (fun _ => by rw [ssz_decode_fixed_vec]; rfl) s hm

/-- **`decode_list_with_max` of `DepositData`**: it agrees with EthLib's `List` of
`max` items. -/
theorem DepositData.decode_list.spec (s : Slice Std.U8) (max : Std.Usize)
    (hs : s.length < 2 ^ 32) :
    libssz_codec.decode.decode_list_with_max
      libssz_types.verif_example.DepositData.Insts.LibsszDecodeSszDecode s max ⦃ r =>
      Agrees (fun v : alloc.vec.Vec libssz_types.verif_example.DepositData =>
          .seq (v.val.map ddV)) r
        (deserialize (.list (.container ddNames ddFields) max.val) (bytes s.val)) ⦄ :=
  decode_fixed_list.spec _ _ ddV 184#usize rfl DepositData.dec_is_fixed_size
    DepositData.dec_fixed_size (by decide)
    (fun s hm => DepositData.ssz_decode_fixed_vec.spec s hm) s max hs


/-! ## `SszList`, `SszVector` and `ProgressiveList` -/

/-- **`SszList` of the codec's `Checkpoint`: `from_ssz_bytes`** agrees with EthLib's `List`. -/
theorem SszListCheckpoint.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.list.SszList
            libssz_codec.verif_example.Checkpoint N =>
          .seq (l.val.map cpToV))
        r (deserialize (.list (.container cpNames cpFields) N.val)
          (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _
    (fun s hs => Checkpoint.decode_list.spec s N hs) s hs

/-- **`SszVector` of the codec's `Checkpoint`: `from_ssz_bytes`** agrees with EthLib's `Vector`, for
`0 < N` and `40 · N` within `usize`. -/
theorem SszVectorCheckpoint.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 40 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun v : libssz_types.vector.SszVector
            libssz_codec.verif_example.Checkpoint N =>
          .seq (v.val.map cpToV))
        r (deserialize (.vector (.container cpNames cpFields) N.val)
          (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => decode_fixed_vector.spec _ _ _ 40#usize rfl (by decide)
      Checkpoint.is_fixed_size Checkpoint.dec_fixed_size
      (fun s max hs => Checkpoint.decode_list.spec s max hs) s N hN hkn hs) s hs

/-- **`ProgressiveList` of the codec's `Checkpoint`: `from_ssz_bytes`** agrees with EthLib's
`ProgressiveList`. -/
theorem ProgressiveListCheckpoint.from_ssz_bytes.spec (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.verif_example.Checkpoint =>
          .seq (l.val.map cpToV))
        r (deserialize (.progressiveList (.container cpNames cpFields) none)
          (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => by
      unfold libssz_codec.alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      exact Checkpoint.decode_list.spec s _ hs) s hs

/-- **`SszList` of the codec's `Fork`: `from_ssz_bytes`** agrees with EthLib's `List`. -/
theorem SszListFork.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.verif_example.Fork.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.list.SszList
            libssz_codec.verif_example.Fork N =>
          .seq (l.val.map forkToV))
        r (deserialize (.list (.container forkNames forkFields) N.val)
          (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _
    (fun s hs => Fork.decode_list.spec s N hs) s hs

/-- **`SszVector` of the codec's `Fork`: `from_ssz_bytes`** agrees with EthLib's `Vector`, for
`0 < N` and `16 · N` within `usize`. -/
theorem SszVectorFork.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 16 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.verif_example.Fork.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun v : libssz_types.vector.SszVector
            libssz_codec.verif_example.Fork N =>
          .seq (v.val.map forkToV))
        r (deserialize (.vector (.container forkNames forkFields) N.val)
          (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => decode_fixed_vector.spec _ _ _ 16#usize rfl (by decide)
      Fork.is_fixed_size Fork.dec_fixed_size
      (fun s max hs => Fork.decode_list.spec s max hs) s N hN hkn hs) s hs

/-- **`ProgressiveList` of the codec's `Fork`: `from_ssz_bytes`** agrees with EthLib's
`ProgressiveList`. -/
theorem ProgressiveListFork.from_ssz_bytes.spec (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.verif_example.Fork.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.verif_example.Fork =>
          .seq (l.val.map forkToV))
        r (deserialize (.progressiveList (.container forkNames forkFields) none)
          (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => by
      unfold libssz_codec.alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      exact Fork.decode_list.spec s _ hs) s hs

/-- **`SszList` of the codec's `BeaconBlockHeader`: `from_ssz_bytes`** agrees with EthLib's `List`.
-/
theorem SszListBeaconBlockHeader.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.list.SszList
            libssz_codec.verif_example.BeaconBlockHeader N =>
          .seq (l.val.map bbhToV))
        r (deserialize (.list (.container bbhNames bbhFields) N.val)
          (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _
    (fun s hs => BeaconBlockHeader.decode_list.spec s N hs) s hs

/-- **`SszVector` of the codec's `BeaconBlockHeader`: `from_ssz_bytes`** agrees with EthLib's
`Vector`, for `0 < N` and `112 · N` within `usize`. -/
theorem SszVectorBeaconBlockHeader.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 112 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun v : libssz_types.vector.SszVector
            libssz_codec.verif_example.BeaconBlockHeader N =>
          .seq (v.val.map bbhToV))
        r (deserialize (.vector (.container bbhNames bbhFields) N.val)
          (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => decode_fixed_vector.spec _ _ _ 112#usize rfl (by decide)
      BeaconBlockHeader.is_fixed_size BeaconBlockHeader.dec_fixed_size
      (fun s max hs => BeaconBlockHeader.decode_list.spec s max hs) s N hN hkn hs) s hs

/-- **`ProgressiveList` of the codec's `BeaconBlockHeader`: `from_ssz_bytes`** agrees with EthLib's
`ProgressiveList`. -/
theorem ProgressiveListBeaconBlockHeader.from_ssz_bytes.spec (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.verif_example.BeaconBlockHeader =>
          .seq (l.val.map bbhToV))
        r (deserialize (.progressiveList (.container bbhNames bbhFields) none)
          (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => by
      unfold libssz_codec.alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      exact BeaconBlockHeader.decode_list.spec s _ hs) s hs

/-- **`SszList` of the codec's `Validator`: `from_ssz_bytes`** agrees with EthLib's `List`. -/
theorem SszListValidator.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.verif_example.Validator.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.list.SszList
            libssz_codec.verif_example.Validator N =>
          .seq (l.val.map valToV))
        r (deserialize (.list (.container valNames valFields) N.val)
          (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _
    (fun s hs => Validator.decode_list.spec s N hs) s hs

/-- **`SszVector` of the codec's `Validator`: `from_ssz_bytes`** agrees with EthLib's `Vector`, for
`0 < N` and `121 · N` within `usize`. -/
theorem SszVectorValidator.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 121 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.verif_example.Validator.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun v : libssz_types.vector.SszVector
            libssz_codec.verif_example.Validator N =>
          .seq (v.val.map valToV))
        r (deserialize (.vector (.container valNames valFields) N.val)
          (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => decode_fixed_vector.spec _ _ _ 121#usize rfl (by decide)
      Validator.is_fixed_size Validator.dec_fixed_size
      (fun s max hs => Validator.decode_list.spec s max hs) s N hN hkn hs) s hs

/-- **`ProgressiveList` of the codec's `Validator`: `from_ssz_bytes`** agrees with EthLib's
`ProgressiveList`. -/
theorem ProgressiveListValidator.from_ssz_bytes.spec (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.verif_example.Validator.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.verif_example.Validator =>
          .seq (l.val.map valToV))
        r (deserialize (.progressiveList (.container valNames valFields) none)
          (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => by
      unfold libssz_codec.alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      exact Validator.decode_list.spec s _ hs) s hs

/-- **`SszList` of the codec's `AttestationData`: `from_ssz_bytes`** agrees with EthLib's `List`. -/
theorem SszListAttestationData.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.verif_example.AttestationData.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.list.SszList
            libssz_codec.verif_example.AttestationData N =>
          .seq (l.val.map adToV))
        r (deserialize (.list (.container adNames adFields) N.val)
          (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _
    (fun s hs => AttestationData.decode_list.spec s N hs) s hs

/-- **`SszVector` of the codec's `AttestationData`: `from_ssz_bytes`** agrees with EthLib's
`Vector`, for `0 < N` and `128 · N` within `usize`. -/
theorem SszVectorAttestationData.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 128 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.verif_example.AttestationData.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun v : libssz_types.vector.SszVector
            libssz_codec.verif_example.AttestationData N =>
          .seq (v.val.map adToV))
        r (deserialize (.vector (.container adNames adFields) N.val)
          (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => decode_fixed_vector.spec _ _ _ 128#usize rfl (by decide)
      AttestationData.is_fixed_size AttestationData.dec_fixed_size
      (fun s max hs => AttestationData.decode_list.spec s max hs) s N hN hkn hs) s hs

/-- **`ProgressiveList` of the codec's `AttestationData`: `from_ssz_bytes`** agrees with EthLib's
`ProgressiveList`. -/
theorem ProgressiveListAttestationData.from_ssz_bytes.spec (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.verif_example.AttestationData.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.verif_example.AttestationData =>
          .seq (l.val.map adToV))
        r (deserialize (.progressiveList (.container adNames adFields) none)
          (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => by
      unfold libssz_codec.alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      exact AttestationData.decode_list.spec s _ hs) s hs

/-- **`SszList` of the tree's `Checkpoint`: `from_ssz_bytes`** agrees with EthLib's `List`. -/
theorem SszListMerkleCheckpoint.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_merkle.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.list.SszList
            libssz_merkle.verif_example.Checkpoint N =>
          .seq (l.val.map Libssz.Merkle.cpV))
        r (deserialize (.list (.container cpNames cpFields) N.val)
          (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _
    (fun s hs => mCheckpoint.decode_list.spec s N hs) s hs

/-- **`SszVector` of the tree's `Checkpoint`: `from_ssz_bytes`** agrees with EthLib's `Vector`, for
`0 < N` and `40 · N` within `usize`. -/
theorem SszVectorMerkleCheckpoint.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 40 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_merkle.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun v : libssz_types.vector.SszVector
            libssz_merkle.verif_example.Checkpoint N =>
          .seq (v.val.map Libssz.Merkle.cpV))
        r (deserialize (.vector (.container cpNames cpFields) N.val)
          (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => decode_fixed_vector.spec _ _ _ 40#usize rfl (by decide)
      mCheckpoint.dec_is_fixed_size mCheckpoint.dec_fixed_size
      (fun s max hs => mCheckpoint.decode_list.spec s max hs) s N hN hkn hs) s hs

/-- **`ProgressiveList` of the tree's `Checkpoint`: `from_ssz_bytes`** agrees with EthLib's
`ProgressiveList`. -/
theorem ProgressiveListMerkleCheckpoint.from_ssz_bytes.spec (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_merkle.verif_example.Checkpoint.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_merkle.verif_example.Checkpoint =>
          .seq (l.val.map Libssz.Merkle.cpV))
        r (deserialize (.progressiveList (.container cpNames cpFields) none)
          (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => by
      unfold libssz_codec.alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      exact mCheckpoint.decode_list.spec s _ hs) s hs

/-- **`SszList` of the tree's `AttestationData`: `from_ssz_bytes`** agrees with EthLib's `List`. -/
theorem SszListMerkleAttestationData.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.list.SszList
            libssz_merkle.verif_example.AttestationData N =>
          .seq (l.val.map Libssz.Merkle.adV))
        r (deserialize (.list (.container adNames adFields) N.val)
          (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _
    (fun s hs => mAD.decode_list.spec s N hs) s hs

/-- **`SszVector` of the tree's `AttestationData`: `from_ssz_bytes`** agrees with EthLib's `Vector`,
for `0 < N` and `128 · N` within `usize`. -/
theorem SszVectorMerkleAttestationData.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 128 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun v : libssz_types.vector.SszVector
            libssz_merkle.verif_example.AttestationData N =>
          .seq (v.val.map Libssz.Merkle.adV))
        r (deserialize (.vector (.container adNames adFields) N.val)
          (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => decode_fixed_vector.spec _ _ _ 128#usize rfl (by decide)
      mAD.dec_is_fixed_size mAD.dec_fixed_size
      (fun s max hs => mAD.decode_list.spec s max hs) s N hN hkn hs) s hs

/-- **`ProgressiveList` of the tree's `AttestationData`: `from_ssz_bytes`** agrees with EthLib's
`ProgressiveList`. -/
theorem ProgressiveListMerkleAttestationData.from_ssz_bytes.spec (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_merkle.verif_example.AttestationData.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_merkle.verif_example.AttestationData =>
          .seq (l.val.map Libssz.Merkle.adV))
        r (deserialize (.progressiveList (.container adNames adFields) none)
          (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => by
      unfold libssz_codec.alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      exact mAD.decode_list.spec s _ hs) s hs

/-- **`SszList` of `DepositData`: `from_ssz_bytes`** agrees with EthLib's `List`. -/
theorem SszListDepositData.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_types.verif_example.DepositData.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.list.SszList
            libssz_types.verif_example.DepositData N =>
          .seq (l.val.map ddV))
        r (deserialize (.list (.container ddNames ddFields) N.val)
          (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _
    (fun s hs => DepositData.decode_list.spec s N hs) s hs

/-- **`SszVector` of `DepositData`: `from_ssz_bytes`** agrees with EthLib's `Vector`, for `0 < N`
and `184 · N` within `usize`. -/
theorem SszVectorDepositData.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 184 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_types.verif_example.DepositData.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun v : libssz_types.vector.SszVector
            libssz_types.verif_example.DepositData N =>
          .seq (v.val.map ddV))
        r (deserialize (.vector (.container ddNames ddFields) N.val)
          (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => decode_fixed_vector.spec _ _ _ 184#usize rfl (by decide)
      DepositData.dec_is_fixed_size DepositData.dec_fixed_size
      (fun s max hs => DepositData.decode_list.spec s max hs) s N hN hkn hs) s hs

/-- **`ProgressiveList` of `DepositData`: `from_ssz_bytes`** agrees with EthLib's `ProgressiveList`.
-/
theorem ProgressiveListDepositData.from_ssz_bytes.spec (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_types.verif_example.DepositData.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_types.verif_example.DepositData =>
          .seq (l.val.map ddV))
        r (deserialize (.progressiveList (.container ddNames ddFields) none)
          (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => by
      unfold libssz_codec.alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      exact DepositData.decode_list.spec s _ hs) s hs

/-- **`SszList` of `Withdrawal`: `from_ssz_bytes`** agrees with EthLib's `List`. -/
theorem SszListWithdrawal.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.list.SszList
            libssz_types.verif_example.Withdrawal N =>
          .seq (l.val.map wdV))
        r (deserialize (.list (.container wdNames wdFields) N.val)
          (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _
    (fun s hs => Withdrawal.decode_list.spec s N hs) s hs

/-- **`SszVector` of `Withdrawal`: `from_ssz_bytes`** agrees with EthLib's `Vector`, for `0 < N` and
`44 · N` within `usize`. -/
theorem SszVectorWithdrawal.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 44 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun v : libssz_types.vector.SszVector
            libssz_types.verif_example.Withdrawal N =>
          .seq (v.val.map wdV))
        r (deserialize (.vector (.container wdNames wdFields) N.val)
          (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => decode_fixed_vector.spec _ _ _ 44#usize rfl (by decide)
      Withdrawal.dec_is_fixed_size Withdrawal.dec_fixed_size
      (fun s max hs => Withdrawal.decode_list.spec s max hs) s N hN hkn hs) s hs

/-- **`ProgressiveList` of `Withdrawal`: `from_ssz_bytes`** agrees with EthLib's `ProgressiveList`.
-/
theorem ProgressiveListWithdrawal.from_ssz_bytes.spec (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_types.verif_example.Withdrawal.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_types.verif_example.Withdrawal =>
          .seq (l.val.map wdV))
        r (deserialize (.progressiveList (.container wdNames wdFields) none)
          (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => by
      unfold libssz_codec.alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      exact Withdrawal.decode_list.spec s _ hs) s hs

end Libssz.SszTypes
