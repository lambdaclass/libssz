module
public import Libssz.SszTypes.Proofs.Instances
public import Libssz.SszTypes.Proofs.AttCodec
public import Libssz.Merkle.Proofs.EthTypes
public import Libssz.Proofs.DerivedSlice
@[expose] public section

/-!
# `SszList`, `SszVector` and `ProgressiveList` of every fixed-size item with a theorem

The encode of the three types is generic in the item (`SszList.ssz_append_fixed.spec` and its
two siblings in `Instances.lean`): it takes the theorem of the item's `ssz_append_fixed_slice`.
This file gives that theorem for the rest of the derived containers, through
`derived_append_fixed_slice.spec` (`Libssz/Proofs/DerivedSlice.lean`), and states the encode
for every fixed-size item that has an encode theorem and no instance yet:

* the containers of `verif_example.rs` of the codec (`Checkpoint`, `Fork`,
  `BeaconBlockHeader`, `Validator`, `AttestationData`), the `AttestationData` of the tree, and
  `DepositData` and `Withdrawal` of the types;
* the `ethereum_types`: the hashes `H32` … `H520` as `byteVector n`, `U64` … `U256` as
  `uint64` … `uint256`, and `U512` as `byteVector 64`.

For the `ethereum_types` it also states the decode, through the list and vector theorems of
`Libssz/Proofs/EthTypes.lean`, and the root: one node per item for the hashes and `U512`
(`SszList.composite_root` and its siblings), the items packed for `U64` … `U256`
(`SszList.limbs_root` and its siblings, from `SszList.basic_root`).
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Ssz
open Libssz.Proofs
open Libssz.Merkle

namespace Libssz.SszTypes

/-! ## Slices of the derived containers of the types -/

open libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode in
/-- **`ssz_append_fixed_slice` of `DepositData`**: the 184-byte encodings of the
items, one after the other. -/
theorem DepositData.ssz_append_fixed_slice.spec
    (items : Slice libssz_types.verif_example.DepositData) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + 184 * items.length ≤ Usize.max) :
    libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice
      items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun x => ddEnc x) ⦄ :=
  derived_append_fixed_slice.spec _ ddEnc 184#usize ddEnc_size
    (fun x out ho => DepositData.ssz_write_fixed.bytes_spec x out ho) _ _ DepositData.fixed_size
    DepositData.has_write_fixed
    ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

open libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode in
/-- **`ssz_append_fixed_slice` of the tree's `AttestationData`**: the 128-byte encodings of the
items, one after the other. -/
theorem MerkleAttestationData.ssz_append_fixed_slice.spec
    (items : Slice libssz_merkle.verif_example.AttestationData) (buf : alloc.vec.Vec Std.U8)
    (h : buf.length + 128 * items.length ≤ Usize.max) :
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice
      items buf ⦃ buf' =>
      bytes buf'.val = bytes buf.val ++ concatParts (items.val.map fun x => adEnc (adC x)) ⦄ :=
  derived_append_fixed_slice.spec _ (fun x => adEnc (adC x)) 128#usize (fun x => adEnc_size (adC x))
    (fun x out ho => mAD.ssz_write_fixed.bytes_spec x out ho) _ _ mAD.fixed_size
    mAD.has_write_fixed
    ssz_append_fixed_slice_loop0_loop0
    (fun _ _ _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0_loop0]; rfl)
    ssz_append_fixed_slice_loop0 (fun _ _ _ _ _ => by rw [ssz_append_fixed_slice_loop0]; rfl)
    ssz_append_fixed_slice_loop1 ssz_append_fixed_slice
    (fun _ _ => by rw [ssz_append_fixed_slice]; rfl) items buf h

/-! ## Encode -/

/-- `SszList<Checkpoint, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListCheckpoint.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.verif_example.Checkpoint N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 40 * l.length < 2 ^ 32)
    (hb : buf.length + 40 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.container cpNames cpFields) N.val)
          (.seq (l.val.map cpToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode
    cpEnc
    (.container cpNames cpFields) cpToV
    40 rfl Checkpoint.enc_is_fixed_size cpEnc_size
    (fun s b hb => Checkpoint.ssz_append_fixed_slice.spec s b hb)
    Checkpoint.ethlib_encode l buf hl hsz hb

/-- `SszVector<Checkpoint, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorCheckpoint.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.verif_example.Checkpoint N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 40 * v.length < 2 ^ 32)
    (hb : buf.length + 40 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.container cpNames cpFields) N.val)
          (.seq (v.val.map cpToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode
    cpEnc
    (.container cpNames cpFields) cpToV
    40 rfl Checkpoint.enc_is_fixed_size cpEnc_size
    (fun s b hb => Checkpoint.ssz_append_fixed_slice.spec s b hb)
    Checkpoint.ethlib_encode v buf hl hsz hb

/-- `ProgressiveList<Checkpoint>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListCheckpoint.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.verif_example.Checkpoint)
    (buf : alloc.vec.Vec Std.U8) (hsz : 40 * l.length < 2 ^ 32)
    (hb : buf.length + 40 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container cpNames cpFields) none)
          (.seq (l.val.map cpToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode
    cpEnc
    (.container cpNames cpFields) cpToV
    40 rfl Checkpoint.enc_is_fixed_size cpEnc_size
    (fun s b hb => Checkpoint.ssz_append_fixed_slice.spec s b hb)
    Checkpoint.ethlib_encode l buf hsz hb

/-- `SszList<Fork, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListFork.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.verif_example.Fork N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 16 * l.length < 2 ^ 32)
    (hb : buf.length + 16 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.Fork.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.container forkNames forkFields) N.val)
          (.seq (l.val.map forkToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.verif_example.Fork.Insts.LibsszEncodeSszEncode
    forkEnc
    (.container forkNames forkFields) forkToV
    16 rfl Fork.enc_is_fixed_size forkEnc_size
    (fun s b hb => Fork.ssz_append_fixed_slice.spec s b hb)
    Fork.ethlib_encode l buf hl hsz hb

/-- `SszVector<Fork, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorFork.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.verif_example.Fork N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 16 * v.length < 2 ^ 32)
    (hb : buf.length + 16 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.Fork.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.container forkNames forkFields) N.val)
          (.seq (v.val.map forkToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.verif_example.Fork.Insts.LibsszEncodeSszEncode
    forkEnc
    (.container forkNames forkFields) forkToV
    16 rfl Fork.enc_is_fixed_size forkEnc_size
    (fun s b hb => Fork.ssz_append_fixed_slice.spec s b hb)
    Fork.ethlib_encode v buf hl hsz hb

/-- `ProgressiveList<Fork>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListFork.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.verif_example.Fork)
    (buf : alloc.vec.Vec Std.U8) (hsz : 16 * l.length < 2 ^ 32)
    (hb : buf.length + 16 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.Fork.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container forkNames forkFields) none)
          (.seq (l.val.map forkToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.verif_example.Fork.Insts.LibsszEncodeSszEncode
    forkEnc
    (.container forkNames forkFields) forkToV
    16 rfl Fork.enc_is_fixed_size forkEnc_size
    (fun s b hb => Fork.ssz_append_fixed_slice.spec s b hb)
    Fork.ethlib_encode l buf hsz hb

/-- `SszList<BeaconBlockHeader, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListBeaconBlockHeader.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.verif_example.BeaconBlockHeader N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 112 * l.length < 2 ^ 32)
    (hb : buf.length + 112 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.container bbhNames bbhFields) N.val)
          (.seq (l.val.map bbhToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode
    bbhEnc
    (.container bbhNames bbhFields) bbhToV
    112 rfl BeaconBlockHeader.enc_is_fixed_size bbhEnc_size
    (fun s b hb => BeaconBlockHeader.ssz_append_fixed_slice.spec s b hb)
    BeaconBlockHeader.ethlib_encode l buf hl hsz hb

/-- `SszVector<BeaconBlockHeader, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorBeaconBlockHeader.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.verif_example.BeaconBlockHeader N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 112 * v.length < 2 ^ 32)
    (hb : buf.length + 112 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.container bbhNames bbhFields) N.val)
          (.seq (v.val.map bbhToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode
    bbhEnc
    (.container bbhNames bbhFields) bbhToV
    112 rfl BeaconBlockHeader.enc_is_fixed_size bbhEnc_size
    (fun s b hb => BeaconBlockHeader.ssz_append_fixed_slice.spec s b hb)
    BeaconBlockHeader.ethlib_encode v buf hl hsz hb

/-- `ProgressiveList<BeaconBlockHeader>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListBeaconBlockHeader.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.verif_example.BeaconBlockHeader)
    (buf : alloc.vec.Vec Std.U8) (hsz : 112 * l.length < 2 ^ 32)
    (hb : buf.length + 112 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container bbhNames bbhFields) none)
          (.seq (l.val.map bbhToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode
    bbhEnc
    (.container bbhNames bbhFields) bbhToV
    112 rfl BeaconBlockHeader.enc_is_fixed_size bbhEnc_size
    (fun s b hb => BeaconBlockHeader.ssz_append_fixed_slice.spec s b hb)
    BeaconBlockHeader.ethlib_encode l buf hsz hb

/-- `SszList<Validator, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListValidator.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.verif_example.Validator N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 121 * l.length < 2 ^ 32)
    (hb : buf.length + 121 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.Validator.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.container valNames valFields) N.val)
          (.seq (l.val.map valToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.verif_example.Validator.Insts.LibsszEncodeSszEncode
    valEnc
    (.container valNames valFields) valToV
    121 rfl Validator.enc_is_fixed_size valEnc_size
    (fun s b hb => Validator.ssz_append_fixed_slice.spec s b hb)
    Validator.ethlib_encode l buf hl hsz hb

/-- `SszVector<Validator, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorValidator.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.verif_example.Validator N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 121 * v.length < 2 ^ 32)
    (hb : buf.length + 121 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.Validator.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.container valNames valFields) N.val)
          (.seq (v.val.map valToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.verif_example.Validator.Insts.LibsszEncodeSszEncode
    valEnc
    (.container valNames valFields) valToV
    121 rfl Validator.enc_is_fixed_size valEnc_size
    (fun s b hb => Validator.ssz_append_fixed_slice.spec s b hb)
    Validator.ethlib_encode v buf hl hsz hb

/-- `ProgressiveList<Validator>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListValidator.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.verif_example.Validator)
    (buf : alloc.vec.Vec Std.U8) (hsz : 121 * l.length < 2 ^ 32)
    (hb : buf.length + 121 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.Validator.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container valNames valFields) none)
          (.seq (l.val.map valToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.verif_example.Validator.Insts.LibsszEncodeSszEncode
    valEnc
    (.container valNames valFields) valToV
    121 rfl Validator.enc_is_fixed_size valEnc_size
    (fun s b hb => Validator.ssz_append_fixed_slice.spec s b hb)
    Validator.ethlib_encode l buf hsz hb

/-- `SszList<AttestationData, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListAttestationData.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.verif_example.AttestationData N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 128 * l.length < 2 ^ 32)
    (hb : buf.length + 128 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.AttestationData.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.container adNames adFields) N.val)
          (.seq (l.val.map adToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.verif_example.AttestationData.Insts.LibsszEncodeSszEncode
    adEnc
    (.container adNames adFields) adToV
    128 rfl AttestationData.enc_is_fixed_size adEnc_size
    (fun s b hb => AttestationData.ssz_append_fixed_slice.spec s b hb)
    AttestationData.ethlib_encode l buf hl hsz hb

/-- `SszVector<AttestationData, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorAttestationData.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.verif_example.AttestationData N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 128 * v.length < 2 ^ 32)
    (hb : buf.length + 128 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.AttestationData.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.container adNames adFields) N.val)
          (.seq (v.val.map adToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.verif_example.AttestationData.Insts.LibsszEncodeSszEncode
    adEnc
    (.container adNames adFields) adToV
    128 rfl AttestationData.enc_is_fixed_size adEnc_size
    (fun s b hb => AttestationData.ssz_append_fixed_slice.spec s b hb)
    AttestationData.ethlib_encode v buf hl hsz hb

/-- `ProgressiveList<AttestationData>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListAttestationData.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.verif_example.AttestationData)
    (buf : alloc.vec.Vec Std.U8) (hsz : 128 * l.length < 2 ^ 32)
    (hb : buf.length + 128 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.verif_example.AttestationData.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container adNames adFields) none)
          (.seq (l.val.map adToV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.verif_example.AttestationData.Insts.LibsszEncodeSszEncode
    adEnc
    (.container adNames adFields) adToV
    128 rfl AttestationData.enc_is_fixed_size adEnc_size
    (fun s b hb => AttestationData.ssz_append_fixed_slice.spec s b hb)
    AttestationData.ethlib_encode l buf hsz hb

/-- `SszList<AttestationData, N>::ssz_append`
(the tree's `AttestationData`) appends the EthLib encoding of a list within its
limit. -/
theorem SszListMerkleAttestationData.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_merkle.verif_example.AttestationData N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 128 * l.length < 2 ^ 32)
    (hb : buf.length + 128 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.container adNames adFields) N.val)
          (.seq (l.val.map Libssz.Merkle.adV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode
    (fun x => adEnc (adC x))
    (.container adNames adFields) Libssz.Merkle.adV
    128 rfl mAD.is_fixed_size (fun x => adEnc_size (adC x))
    (fun s b hb => MerkleAttestationData.ssz_append_fixed_slice.spec s b hb)
    (fun x => AttestationData.ethlib_encode (adC x)) l buf hl hsz hb

/-- `SszVector<AttestationData, N>::ssz_append`
(the tree's `AttestationData`) appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorMerkleAttestationData.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_merkle.verif_example.AttestationData N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 128 * v.length < 2 ^ 32)
    (hb : buf.length + 128 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.container adNames adFields) N.val)
          (.seq (v.val.map Libssz.Merkle.adV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode
    (fun x => adEnc (adC x))
    (.container adNames adFields) Libssz.Merkle.adV
    128 rfl mAD.is_fixed_size (fun x => adEnc_size (adC x))
    (fun s b hb => MerkleAttestationData.ssz_append_fixed_slice.spec s b hb)
    (fun x => AttestationData.ethlib_encode (adC x)) v buf hl hsz hb

/-- `ProgressiveList<AttestationData>::ssz_append`
(the tree's `AttestationData`) appends the EthLib encoding. -/
theorem ProgressiveListMerkleAttestationData.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_merkle.verif_example.AttestationData)
    (buf : alloc.vec.Vec Std.U8) (hsz : 128 * l.length < 2 ^ 32)
    (hb : buf.length + 128 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container adNames adFields) none)
          (.seq (l.val.map Libssz.Merkle.adV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode
    (fun x => adEnc (adC x))
    (.container adNames adFields) Libssz.Merkle.adV
    128 rfl mAD.is_fixed_size (fun x => adEnc_size (adC x))
    (fun s b hb => MerkleAttestationData.ssz_append_fixed_slice.spec s b hb)
    (fun x => AttestationData.ethlib_encode (adC x)) l buf hsz hb

/-- `SszList<DepositData, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListDepositData.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.DepositData N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 184 * l.length < 2 ^ 32)
    (hb : buf.length + 184 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.container ddNames ddFields) N.val)
          (.seq (l.val.map ddV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode
    ddEnc
    (.container ddNames ddFields) ddV
    184 rfl DepositData.is_fixed_size ddEnc_size
    (fun s b hb => DepositData.ssz_append_fixed_slice.spec s b hb)
    DepositData.ethlib_encode l buf hl hsz hb

/-- `SszVector<DepositData, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorDepositData.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.DepositData N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 184 * v.length < 2 ^ 32)
    (hb : buf.length + 184 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.container ddNames ddFields) N.val)
          (.seq (v.val.map ddV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode
    ddEnc
    (.container ddNames ddFields) ddV
    184 rfl DepositData.is_fixed_size ddEnc_size
    (fun s b hb => DepositData.ssz_append_fixed_slice.spec s b hb)
    DepositData.ethlib_encode v buf hl hsz hb

/-- `ProgressiveList<DepositData>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListDepositData.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_types.verif_example.DepositData)
    (buf : alloc.vec.Vec Std.U8) (hsz : 184 * l.length < 2 ^ 32)
    (hb : buf.length + 184 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container ddNames ddFields) none)
          (.seq (l.val.map ddV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode
    ddEnc
    (.container ddNames ddFields) ddV
    184 rfl DepositData.is_fixed_size ddEnc_size
    (fun s b hb => DepositData.ssz_append_fixed_slice.spec s b hb)
    DepositData.ethlib_encode l buf hsz hb

/-- `SszVector<Withdrawal, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorWithdrawal.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.Withdrawal N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 44 * v.length < 2 ^ 32)
    (hb : buf.length + 44 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.container wdNames wdFields) N.val)
          (.seq (v.val.map wdV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode
    wdEnc
    (.container wdNames wdFields) wdV
    44 rfl Withdrawal.is_fixed_size wdEnc_size
    (fun s b hb => Withdrawal.ssz_append_fixed_slice.spec s b hb)
    Withdrawal.ethlib_encode v buf hl hsz hb

/-- `ProgressiveList<Withdrawal>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListWithdrawal.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_types.verif_example.Withdrawal)
    (buf : alloc.vec.Vec Std.U8) (hsz : 44 * l.length < 2 ^ 32)
    (hb : buf.length + 44 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.container wdNames wdFields) none)
          (.seq (l.val.map wdV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode
    wdEnc
    (.container wdNames wdFields) wdV
    44 rfl Withdrawal.is_fixed_size wdEnc_size
    (fun s b hb => Withdrawal.ssz_append_fixed_slice.spec s b hb)
    Withdrawal.ethlib_encode l buf hsz hb

/-- `SszList<H32, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListEthH32.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.ethereum_types.hash.H32 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 4 * l.length < 2 ^ 32)
    (hb : buf.length + 4 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.byteVector 4) N.val)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 4) (fun a => .bytes (bytes a.val))
    4 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH32.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 4 4#usize rfl (by decide) a) l buf hl hsz hb

/-- `SszVector<H32, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorEthH32.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.ethereum_types.hash.H32 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 4 * v.length < 2 ^ 32)
    (hb : buf.length + 4 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.byteVector 4) N.val)
          (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 4) (fun a => .bytes (bytes a.val))
    4 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH32.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 4 4#usize rfl (by decide) a) v buf hl hsz hb

/-- `ProgressiveList<H32>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListEthH32.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.ethereum_types.hash.H32)
    (buf : alloc.vec.Vec Std.U8) (hsz : 4 * l.length < 2 ^ 32)
    (hb : buf.length + 4 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.byteVector 4) none)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 4) (fun a => .bytes (bytes a.val))
    4 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH32.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 4 4#usize rfl (by decide) a) l buf hsz hb

/-- `SszList<H64, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListEthH64.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.ethereum_types.hash.H64 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 8 * l.length < 2 ^ 32)
    (hb : buf.length + 8 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.byteVector 8) N.val)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 8) (fun a => .bytes (bytes a.val))
    8 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH64.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 8 8#usize rfl (by decide) a) l buf hl hsz hb

/-- `SszVector<H64, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorEthH64.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.ethereum_types.hash.H64 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 8 * v.length < 2 ^ 32)
    (hb : buf.length + 8 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.byteVector 8) N.val)
          (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 8) (fun a => .bytes (bytes a.val))
    8 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH64.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 8 8#usize rfl (by decide) a) v buf hl hsz hb

/-- `ProgressiveList<H64>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListEthH64.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.ethereum_types.hash.H64)
    (buf : alloc.vec.Vec Std.U8) (hsz : 8 * l.length < 2 ^ 32)
    (hb : buf.length + 8 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.byteVector 8) none)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 8) (fun a => .bytes (bytes a.val))
    8 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH64.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 8 8#usize rfl (by decide) a) l buf hsz hb

/-- `SszList<H128, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListEthH128.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.primitive_types.H128 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 16 * l.length < 2 ^ 32)
    (hb : buf.length + 16 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.H128.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.byteVector 16) N.val)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.primitive_types.H128.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 16) (fun a => .bytes (bytes a.val))
    16 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH128.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 16 16#usize rfl (by decide) a) l buf hl hsz hb

/-- `SszVector<H128, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorEthH128.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.primitive_types.H128 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 16 * v.length < 2 ^ 32)
    (hb : buf.length + 16 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.H128.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.byteVector 16) N.val)
          (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.primitive_types.H128.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 16) (fun a => .bytes (bytes a.val))
    16 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH128.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 16 16#usize rfl (by decide) a) v buf hl hsz hb

/-- `ProgressiveList<H128>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListEthH128.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.primitive_types.H128)
    (buf : alloc.vec.Vec Std.U8) (hsz : 16 * l.length < 2 ^ 32)
    (hb : buf.length + 16 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.H128.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.byteVector 16) none)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.primitive_types.H128.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 16) (fun a => .bytes (bytes a.val))
    16 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH128.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 16 16#usize rfl (by decide) a) l buf hsz hb

/-- `SszList<H160, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListEthH160.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.primitive_types.H160 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 20 * l.length < 2 ^ 32)
    (hb : buf.length + 20 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.H160.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.byteVector 20) N.val)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.primitive_types.H160.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 20) (fun a => .bytes (bytes a.val))
    20 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH160.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 20 20#usize rfl (by decide) a) l buf hl hsz hb

/-- `SszVector<H160, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorEthH160.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.primitive_types.H160 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 20 * v.length < 2 ^ 32)
    (hb : buf.length + 20 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.H160.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.byteVector 20) N.val)
          (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.primitive_types.H160.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 20) (fun a => .bytes (bytes a.val))
    20 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH160.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 20 20#usize rfl (by decide) a) v buf hl hsz hb

/-- `ProgressiveList<H160>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListEthH160.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.primitive_types.H160)
    (buf : alloc.vec.Vec Std.U8) (hsz : 20 * l.length < 2 ^ 32)
    (hb : buf.length + 20 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.H160.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.byteVector 20) none)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.primitive_types.H160.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 20) (fun a => .bytes (bytes a.val))
    20 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH160.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 20 20#usize rfl (by decide) a) l buf hsz hb

/-- `SszList<H256, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListEthH256.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.primitive_types.H256 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 32 * l.length < 2 ^ 32)
    (hb : buf.length + 32 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.H256.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.byteVector 32) N.val)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.primitive_types.H256.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 32) (fun a => .bytes (bytes a.val))
    32 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH256.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 32 32#usize rfl (by decide) a) l buf hl hsz hb

/-- `SszVector<H256, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorEthH256.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.primitive_types.H256 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 32 * v.length < 2 ^ 32)
    (hb : buf.length + 32 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.H256.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.byteVector 32) N.val)
          (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.primitive_types.H256.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 32) (fun a => .bytes (bytes a.val))
    32 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH256.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 32 32#usize rfl (by decide) a) v buf hl hsz hb

/-- `ProgressiveList<H256>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListEthH256.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.primitive_types.H256)
    (buf : alloc.vec.Vec Std.U8) (hsz : 32 * l.length < 2 ^ 32)
    (hb : buf.length + 32 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.H256.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.byteVector 32) none)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.primitive_types.H256.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 32) (fun a => .bytes (bytes a.val))
    32 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH256.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 32 32#usize rfl (by decide) a) l buf hsz hb

/-- `SszList<H264, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListEthH264.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.ethereum_types.hash.H264 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 33 * l.length < 2 ^ 32)
    (hb : buf.length + 33 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.byteVector 33) N.val)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 33) (fun a => .bytes (bytes a.val))
    33 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH264.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 33 33#usize rfl (by decide) a) l buf hl hsz hb

/-- `SszVector<H264, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorEthH264.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.ethereum_types.hash.H264 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 33 * v.length < 2 ^ 32)
    (hb : buf.length + 33 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.byteVector 33) N.val)
          (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 33) (fun a => .bytes (bytes a.val))
    33 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH264.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 33 33#usize rfl (by decide) a) v buf hl hsz hb

/-- `ProgressiveList<H264>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListEthH264.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.ethereum_types.hash.H264)
    (buf : alloc.vec.Vec Std.U8) (hsz : 33 * l.length < 2 ^ 32)
    (hb : buf.length + 33 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.byteVector 33) none)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 33) (fun a => .bytes (bytes a.val))
    33 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH264.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 33 33#usize rfl (by decide) a) l buf hsz hb

/-- `SszList<H512, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListEthH512.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.primitive_types.H512 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 64 * l.length < 2 ^ 32)
    (hb : buf.length + 64 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.H512.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.byteVector 64) N.val)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.primitive_types.H512.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 64) (fun a => .bytes (bytes a.val))
    64 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH512.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 64 64#usize rfl (by decide) a) l buf hl hsz hb

/-- `SszVector<H512, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorEthH512.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.primitive_types.H512 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 64 * v.length < 2 ^ 32)
    (hb : buf.length + 64 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.H512.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.byteVector 64) N.val)
          (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.primitive_types.H512.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 64) (fun a => .bytes (bytes a.val))
    64 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH512.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 64 64#usize rfl (by decide) a) v buf hl hsz hb

/-- `ProgressiveList<H512>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListEthH512.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.primitive_types.H512)
    (buf : alloc.vec.Vec Std.U8) (hsz : 64 * l.length < 2 ^ 32)
    (hb : buf.length + 64 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.H512.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.byteVector 64) none)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.primitive_types.H512.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 64) (fun a => .bytes (bytes a.val))
    64 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH512.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 64 64#usize rfl (by decide) a) l buf hsz hb

/-- `SszList<H520, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListEthH520.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.ethereum_types.hash.H520 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 65 * l.length < 2 ^ 32)
    (hb : buf.length + 65 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.byteVector 65) N.val)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 65) (fun a => .bytes (bytes a.val))
    65 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH520.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 65 65#usize rfl (by decide) a) l buf hl hsz hb

/-- `SszVector<H520, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorEthH520.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.ethereum_types.hash.H520 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 65 * v.length < 2 ^ 32)
    (hb : buf.length + 65 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.byteVector 65) N.val)
          (.seq (v.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 65) (fun a => .bytes (bytes a.val))
    65 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH520.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 65 65#usize rfl (by decide) a) v buf hl hsz hb

/-- `ProgressiveList<H520>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListEthH520.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.ethereum_types.hash.H520)
    (buf : alloc.vec.Vec Std.U8) (hsz : 65 * l.length < 2 ^ 32)
    (hb : buf.length + 65 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.byteVector 65) none)
          (.seq (l.val.map (fun a => .bytes (bytes a.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode
    (fun a => bytes a.val)
    (.byteVector 65) (fun a => .bytes (bytes a.val))
    65 rfl rfl (fun _ => by simp)
    (fun s b hb => Libssz.Proofs.EthH520.ssz_append_fixed_slice.spec s b hb)
    (fun a => ArrayU8N.ser' 65 65#usize rfl (by decide) a) l buf hsz hb

/-- `SszList<U64, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListEthU64.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.ethereum_types.uint.U64 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 8 * l.length < 2 ^ 32)
    (hb : buf.length + 8 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list Desc.uint64 N.val)
          (.seq (l.val.map (fun x => .uint (limbsValue x.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode
    (fun x => uintBytes 8 (limbsValue x.val))
    Desc.uint64 (fun x => .uint (limbsValue x.val))
    8 rfl rfl (fun _ => uintBytes_size _ _)
    (fun s b hb => Libssz.Proofs.EthU64.ssz_append_fixed_slice.spec s b hb)
    (fun x => uint_serialize_eq 8#usize (by rfl) x) l buf hl hsz hb

/-- `SszVector<U64, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorEthU64.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.ethereum_types.uint.U64 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 8 * v.length < 2 ^ 32)
    (hb : buf.length + 8 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector Desc.uint64 N.val)
          (.seq (v.val.map (fun x => .uint (limbsValue x.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode
    (fun x => uintBytes 8 (limbsValue x.val))
    Desc.uint64 (fun x => .uint (limbsValue x.val))
    8 rfl rfl (fun _ => uintBytes_size _ _)
    (fun s b hb => Libssz.Proofs.EthU64.ssz_append_fixed_slice.spec s b hb)
    (fun x => uint_serialize_eq 8#usize (by rfl) x) v buf hl hsz hb

/-- `ProgressiveList<U64>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListEthU64.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.ethereum_types.uint.U64)
    (buf : alloc.vec.Vec Std.U8) (hsz : 8 * l.length < 2 ^ 32)
    (hb : buf.length + 8 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList Desc.uint64 none)
          (.seq (l.val.map (fun x => .uint (limbsValue x.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode
    (fun x => uintBytes 8 (limbsValue x.val))
    Desc.uint64 (fun x => .uint (limbsValue x.val))
    8 rfl rfl (fun _ => uintBytes_size _ _)
    (fun s b hb => Libssz.Proofs.EthU64.ssz_append_fixed_slice.spec s b hb)
    (fun x => uint_serialize_eq 8#usize (by rfl) x) l buf hsz hb

/-- `SszList<U128, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListEthU128.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.primitive_types.U128 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 16 * l.length < 2 ^ 32)
    (hb : buf.length + 16 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.U128.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list Desc.uint128 N.val)
          (.seq (l.val.map (fun x => .uint (limbsValue x.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.primitive_types.U128.Insts.LibsszEncodeSszEncode
    (fun x => uintBytes 16 (limbsValue x.val))
    Desc.uint128 (fun x => .uint (limbsValue x.val))
    16 rfl rfl (fun _ => uintBytes_size _ _)
    (fun s b hb => Libssz.Proofs.EthU128.ssz_append_fixed_slice.spec s b hb)
    (fun x => uint_serialize_eq 16#usize (by rfl) x) l buf hl hsz hb

/-- `SszVector<U128, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorEthU128.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.primitive_types.U128 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 16 * v.length < 2 ^ 32)
    (hb : buf.length + 16 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.U128.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector Desc.uint128 N.val)
          (.seq (v.val.map (fun x => .uint (limbsValue x.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.primitive_types.U128.Insts.LibsszEncodeSszEncode
    (fun x => uintBytes 16 (limbsValue x.val))
    Desc.uint128 (fun x => .uint (limbsValue x.val))
    16 rfl rfl (fun _ => uintBytes_size _ _)
    (fun s b hb => Libssz.Proofs.EthU128.ssz_append_fixed_slice.spec s b hb)
    (fun x => uint_serialize_eq 16#usize (by rfl) x) v buf hl hsz hb

/-- `ProgressiveList<U128>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListEthU128.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.primitive_types.U128)
    (buf : alloc.vec.Vec Std.U8) (hsz : 16 * l.length < 2 ^ 32)
    (hb : buf.length + 16 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.U128.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList Desc.uint128 none)
          (.seq (l.val.map (fun x => .uint (limbsValue x.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.primitive_types.U128.Insts.LibsszEncodeSszEncode
    (fun x => uintBytes 16 (limbsValue x.val))
    Desc.uint128 (fun x => .uint (limbsValue x.val))
    16 rfl rfl (fun _ => uintBytes_size _ _)
    (fun s b hb => Libssz.Proofs.EthU128.ssz_append_fixed_slice.spec s b hb)
    (fun x => uint_serialize_eq 16#usize (by rfl) x) l buf hsz hb

/-- `SszList<U256, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListEthU256.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.primitive_types.U256 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 32 * l.length < 2 ^ 32)
    (hb : buf.length + 32 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.U256.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list Desc.uint256 N.val)
          (.seq (l.val.map (fun x => .uint (limbsValue x.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.primitive_types.U256.Insts.LibsszEncodeSszEncode
    (fun x => uintBytes 32 (limbsValue x.val))
    Desc.uint256 (fun x => .uint (limbsValue x.val))
    32 rfl rfl (fun _ => uintBytes_size _ _)
    (fun s b hb => Libssz.Proofs.EthU256.ssz_append_fixed_slice.spec s b hb)
    (fun x => uint_serialize_eq 32#usize (by rfl) x) l buf hl hsz hb

/-- `SszVector<U256, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorEthU256.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.primitive_types.U256 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 32 * v.length < 2 ^ 32)
    (hb : buf.length + 32 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.U256.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector Desc.uint256 N.val)
          (.seq (v.val.map (fun x => .uint (limbsValue x.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.primitive_types.U256.Insts.LibsszEncodeSszEncode
    (fun x => uintBytes 32 (limbsValue x.val))
    Desc.uint256 (fun x => .uint (limbsValue x.val))
    32 rfl rfl (fun _ => uintBytes_size _ _)
    (fun s b hb => Libssz.Proofs.EthU256.ssz_append_fixed_slice.spec s b hb)
    (fun x => uint_serialize_eq 32#usize (by rfl) x) v buf hl hsz hb

/-- `ProgressiveList<U256>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListEthU256.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.primitive_types.U256)
    (buf : alloc.vec.Vec Std.U8) (hsz : 32 * l.length < 2 ^ 32)
    (hb : buf.length + 32 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.U256.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList Desc.uint256 none)
          (.seq (l.val.map (fun x => .uint (limbsValue x.val)))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.primitive_types.U256.Insts.LibsszEncodeSszEncode
    (fun x => uintBytes 32 (limbsValue x.val))
    Desc.uint256 (fun x => .uint (limbsValue x.val))
    32 rfl rfl (fun _ => uintBytes_size _ _)
    (fun s b hb => Libssz.Proofs.EthU256.ssz_append_fixed_slice.spec s b hb)
    (fun x => uint_serialize_eq 32#usize (by rfl) x) l buf hsz hb

/-- `SszList<U512, N>::ssz_append` appends the EthLib encoding of a list within its
limit. -/
theorem SszListEthU512.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.primitive_types.U512 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 64 * l.length < 2 ^ 32)
    (hb : buf.length + 64 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.U512.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.byteVector 64) N.val)
          (.seq (l.val.map (fun x => .bytes (uintBytes 64 (limbsValue x.val))))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec
    libssz_codec.primitive_types.U512.Insts.LibsszEncodeSszEncode
    (fun x => uintBytes 64 (limbsValue x.val))
    (.byteVector 64) (fun x => .bytes (uintBytes 64 (limbsValue x.val)))
    64 rfl rfl (fun _ => uintBytes_size _ _)
    (fun s b hb => Libssz.Proofs.EthU512.ssz_append_fixed_slice.spec s b hb)
    (fun x => uint512_serialize_eq x) l buf hl hsz hb

/-- `SszVector<U512, N>::ssz_append` appends the EthLib encoding of a vector that
holds its `N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorEthU512.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.primitive_types.U512 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 64 * v.length < 2 ^ 32)
    (hb : buf.length + 64 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.U512.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.byteVector 64) N.val)
          (.seq (v.val.map (fun x => .bytes (uintBytes 64 (limbsValue x.val))))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszVector.ssz_append_fixed.spec
    libssz_codec.primitive_types.U512.Insts.LibsszEncodeSszEncode
    (fun x => uintBytes 64 (limbsValue x.val))
    (.byteVector 64) (fun x => .bytes (uintBytes 64 (limbsValue x.val)))
    64 rfl rfl (fun _ => uintBytes_size _ _)
    (fun s b hb => Libssz.Proofs.EthU512.ssz_append_fixed_slice.spec s b hb)
    (fun x => uint512_serialize_eq x) v buf hl hsz hb

/-- `ProgressiveList<U512>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListEthU512.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.primitive_types.U512)
    (buf : alloc.vec.Vec Std.U8) (hsz : 64 * l.length < 2 ^ 32)
    (hb : buf.length + 64 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.primitive_types.U512.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.byteVector 64) none)
          (.seq (l.val.map (fun x => .bytes (uintBytes 64 (limbsValue x.val))))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  ProgressiveList.ssz_append_fixed.spec
    libssz_codec.primitive_types.U512.Insts.LibsszEncodeSszEncode
    (fun x => uintBytes 64 (limbsValue x.val))
    (.byteVector 64) (fun x => .bytes (uintBytes 64 (limbsValue x.val)))
    64 rfl rfl (fun _ => uintBytes_size _ _)
    (fun s b hb => Libssz.Proofs.EthU512.ssz_append_fixed_slice.spec s b hb)
    (fun x => uint512_serialize_eq x) l buf hsz hb

/-! ## Decode of the `ethereum_types` -/

/-- `SszList<H32, N>::from_ssz_bytes`. -/
theorem SszListEthH32.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.ethereum_types.hash.H32.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList libssz_codec.ethereum_types.hash.H32 N =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.list (.byteVector 4) N.val) (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => EthH32.decode_list.spec s N hs) s hs

/-- `SszVector<H32, N>::from_ssz_bytes`, for `0 < N` and `4 · N` within `usize`. -/
theorem SszVectorEthH32.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 4 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.ethereum_types.hash.H32.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector libssz_codec.ethereum_types.hash.H32 N =>
          .seq (v.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.vector (.byteVector 4) N.val) (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => EthH32.decode_vector.spec s N hN hkn hs) s hs

/-- `ProgressiveList<H32>::from_ssz_bytes`. -/
theorem ProgressiveListEthH32.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.ethereum_types.hash.H32.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.ethereum_types.hash.H32 =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.progressiveList (.byteVector 4) none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => EthH32.vec_from_ssz_bytes.spec s hs) s hs

/-- `SszList<H64, N>::from_ssz_bytes`. -/
theorem SszListEthH64.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.ethereum_types.hash.H64.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList libssz_codec.ethereum_types.hash.H64 N =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.list (.byteVector 8) N.val) (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => EthH64.decode_list.spec s N hs) s hs

/-- `SszVector<H64, N>::from_ssz_bytes`, for `0 < N` and `8 · N` within `usize`. -/
theorem SszVectorEthH64.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 8 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.ethereum_types.hash.H64.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector libssz_codec.ethereum_types.hash.H64 N =>
          .seq (v.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.vector (.byteVector 8) N.val) (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => EthH64.decode_vector.spec s N hN hkn hs) s hs

/-- `ProgressiveList<H64>::from_ssz_bytes`. -/
theorem ProgressiveListEthH64.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.ethereum_types.hash.H64.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.ethereum_types.hash.H64 =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.progressiveList (.byteVector 8) none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => EthH64.vec_from_ssz_bytes.spec s hs) s hs

/-- `SszList<H128, N>::from_ssz_bytes`. -/
theorem SszListEthH128.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.primitive_types.H128.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList libssz_codec.primitive_types.H128 N =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.list (.byteVector 16) N.val) (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => EthH128.decode_list.spec s N hs) s hs

/-- `SszVector<H128, N>::from_ssz_bytes`, for `0 < N` and `16 · N` within `usize`. -/
theorem SszVectorEthH128.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 16 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.primitive_types.H128.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector libssz_codec.primitive_types.H128 N =>
          .seq (v.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.vector (.byteVector 16) N.val) (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => EthH128.decode_vector.spec s N hN hkn hs) s hs

/-- `ProgressiveList<H128>::from_ssz_bytes`. -/
theorem ProgressiveListEthH128.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.primitive_types.H128.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.primitive_types.H128 =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.progressiveList (.byteVector 16) none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => EthH128.vec_from_ssz_bytes.spec s hs) s hs

/-- `SszList<H160, N>::from_ssz_bytes`. -/
theorem SszListEthH160.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.primitive_types.H160.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList libssz_codec.primitive_types.H160 N =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.list (.byteVector 20) N.val) (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => EthH160.decode_list.spec s N hs) s hs

/-- `SszVector<H160, N>::from_ssz_bytes`, for `0 < N` and `20 · N` within `usize`. -/
theorem SszVectorEthH160.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 20 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.primitive_types.H160.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector libssz_codec.primitive_types.H160 N =>
          .seq (v.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.vector (.byteVector 20) N.val) (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => EthH160.decode_vector.spec s N hN hkn hs) s hs

/-- `ProgressiveList<H160>::from_ssz_bytes`. -/
theorem ProgressiveListEthH160.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.primitive_types.H160.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.primitive_types.H160 =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.progressiveList (.byteVector 20) none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => EthH160.vec_from_ssz_bytes.spec s hs) s hs

/-- `SszList<H256, N>::from_ssz_bytes`. -/
theorem SszListEthH256.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.primitive_types.H256.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList libssz_codec.primitive_types.H256 N =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.list (.byteVector 32) N.val) (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => EthH256.decode_list.spec s N hs) s hs

/-- `SszVector<H256, N>::from_ssz_bytes`, for `0 < N` and `32 · N` within `usize`. -/
theorem SszVectorEthH256.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 32 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.primitive_types.H256.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector libssz_codec.primitive_types.H256 N =>
          .seq (v.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.vector (.byteVector 32) N.val) (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => EthH256.decode_vector.spec s N hN hkn hs) s hs

/-- `ProgressiveList<H256>::from_ssz_bytes`. -/
theorem ProgressiveListEthH256.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.primitive_types.H256.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.primitive_types.H256 =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.progressiveList (.byteVector 32) none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => EthH256.vec_from_ssz_bytes.spec s hs) s hs

/-- `SszList<H264, N>::from_ssz_bytes`. -/
theorem SszListEthH264.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.ethereum_types.hash.H264.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList libssz_codec.ethereum_types.hash.H264 N =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.list (.byteVector 33) N.val) (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => EthH264.decode_list.spec s N hs) s hs

/-- `SszVector<H264, N>::from_ssz_bytes`, for `0 < N` and `33 · N` within `usize`. -/
theorem SszVectorEthH264.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 33 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.ethereum_types.hash.H264.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector libssz_codec.ethereum_types.hash.H264 N =>
          .seq (v.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.vector (.byteVector 33) N.val) (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => EthH264.decode_vector.spec s N hN hkn hs) s hs

/-- `ProgressiveList<H264>::from_ssz_bytes`. -/
theorem ProgressiveListEthH264.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.ethereum_types.hash.H264.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.ethereum_types.hash.H264 =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.progressiveList (.byteVector 33) none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => EthH264.vec_from_ssz_bytes.spec s hs) s hs

/-- `SszList<H512, N>::from_ssz_bytes`. -/
theorem SszListEthH512.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.primitive_types.H512.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList libssz_codec.primitive_types.H512 N =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.list (.byteVector 64) N.val) (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => EthH512.decode_list.spec s N hs) s hs

/-- `SszVector<H512, N>::from_ssz_bytes`, for `0 < N` and `64 · N` within `usize`. -/
theorem SszVectorEthH512.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 64 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.primitive_types.H512.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector libssz_codec.primitive_types.H512 N =>
          .seq (v.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.vector (.byteVector 64) N.val) (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => EthH512.decode_vector.spec s N hN hkn hs) s hs

/-- `ProgressiveList<H512>::from_ssz_bytes`. -/
theorem ProgressiveListEthH512.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.primitive_types.H512.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.primitive_types.H512 =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.progressiveList (.byteVector 64) none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => EthH512.vec_from_ssz_bytes.spec s hs) s hs

/-- `SszList<H520, N>::from_ssz_bytes`. -/
theorem SszListEthH520.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.ethereum_types.hash.H520.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList libssz_codec.ethereum_types.hash.H520 N =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.list (.byteVector 65) N.val) (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => EthH520.decode_list.spec s N hs) s hs

/-- `SszVector<H520, N>::from_ssz_bytes`, for `0 < N` and `65 · N` within `usize`. -/
theorem SszVectorEthH520.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 65 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.ethereum_types.hash.H520.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector libssz_codec.ethereum_types.hash.H520 N =>
          .seq (v.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.vector (.byteVector 65) N.val) (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => EthH520.decode_vector.spec s N hN hkn hs) s hs

/-- `ProgressiveList<H520>::from_ssz_bytes`. -/
theorem ProgressiveListEthH520.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.ethereum_types.hash.H520.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.ethereum_types.hash.H520 =>
          .seq (l.val.map (fun a => .bytes (bytes a.val))))
        r (deserialize (.progressiveList (.byteVector 65) none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => EthH520.vec_from_ssz_bytes.spec s hs) s hs

/-- `SszList<U64, N>::from_ssz_bytes`. -/
theorem SszListEthU64.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.ethereum_types.uint.U64.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList libssz_codec.ethereum_types.uint.U64 N =>
          .seq (l.val.map (fun x => .uint (limbsValue x.val))))
        r (deserialize (.list Desc.uint64 N.val) (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => EthU64.decode_list.spec s N hs) s hs

/-- `SszVector<U64, N>::from_ssz_bytes`, for `0 < N` and `8 · N` within `usize`. -/
theorem SszVectorEthU64.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 8 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.ethereum_types.uint.U64.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector libssz_codec.ethereum_types.uint.U64 N =>
          .seq (v.val.map (fun x => .uint (limbsValue x.val))))
        r (deserialize (.vector Desc.uint64 N.val) (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => EthU64.decode_vector.spec s N hN hkn hs) s hs

/-- `ProgressiveList<U64>::from_ssz_bytes`. -/
theorem ProgressiveListEthU64.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.ethereum_types.uint.U64.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.ethereum_types.uint.U64 =>
          .seq (l.val.map (fun x => .uint (limbsValue x.val))))
        r (deserialize (.progressiveList Desc.uint64 none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => EthU64.vec_from_ssz_bytes.spec s hs) s hs

/-- `SszList<U128, N>::from_ssz_bytes`. -/
theorem SszListEthU128.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.primitive_types.U128.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList libssz_codec.primitive_types.U128 N =>
          .seq (l.val.map (fun x => .uint (limbsValue x.val))))
        r (deserialize (.list Desc.uint128 N.val) (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => EthU128.decode_list.spec s N hs) s hs

/-- `SszVector<U128, N>::from_ssz_bytes`, for `0 < N` and `16 · N` within `usize`. -/
theorem SszVectorEthU128.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 16 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.primitive_types.U128.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector libssz_codec.primitive_types.U128 N =>
          .seq (v.val.map (fun x => .uint (limbsValue x.val))))
        r (deserialize (.vector Desc.uint128 N.val) (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => EthU128.decode_vector.spec s N hN hkn hs) s hs

/-- `ProgressiveList<U128>::from_ssz_bytes`. -/
theorem ProgressiveListEthU128.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.primitive_types.U128.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.primitive_types.U128 =>
          .seq (l.val.map (fun x => .uint (limbsValue x.val))))
        r (deserialize (.progressiveList Desc.uint128 none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => EthU128.vec_from_ssz_bytes.spec s hs) s hs

/-- `SszList<U256, N>::from_ssz_bytes`. -/
theorem SszListEthU256.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.primitive_types.U256.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList libssz_codec.primitive_types.U256 N =>
          .seq (l.val.map (fun x => .uint (limbsValue x.val))))
        r (deserialize (.list Desc.uint256 N.val) (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => EthU256.decode_list.spec s N hs) s hs

/-- `SszVector<U256, N>::from_ssz_bytes`, for `0 < N` and `32 · N` within `usize`. -/
theorem SszVectorEthU256.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 32 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.primitive_types.U256.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector libssz_codec.primitive_types.U256 N =>
          .seq (v.val.map (fun x => .uint (limbsValue x.val))))
        r (deserialize (.vector Desc.uint256 N.val) (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => EthU256.decode_vector.spec s N hN hkn hs) s hs

/-- `ProgressiveList<U256>::from_ssz_bytes`. -/
theorem ProgressiveListEthU256.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.primitive_types.U256.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.primitive_types.U256 =>
          .seq (l.val.map (fun x => .uint (limbsValue x.val))))
        r (deserialize (.progressiveList Desc.uint256 none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => EthU256.vec_from_ssz_bytes.spec s hs) s hs

/-- `SszList<U512, N>::from_ssz_bytes`. -/
theorem SszListEthU512.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.primitive_types.U512.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList libssz_codec.primitive_types.U512 N =>
          .seq (l.val.map (fun x => .bytes (uintBytes 64 (limbsValue x.val)))))
        r (deserialize (.list (.byteVector 64) N.val) (bytes s.val)) ⦄ :=
  SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => EthU512.decode_list.spec s N hs) s hs

/-- `SszVector<U512, N>::from_ssz_bytes`, for `0 < N` and `64 · N` within `usize`. -/
theorem SszVectorEthU512.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hkn : 64 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.primitive_types.U512.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector libssz_codec.primitive_types.U512 N =>
          .seq (v.val.map (fun x => .bytes (uintBytes 64 (limbsValue x.val)))))
        r (deserialize (.vector (.byteVector 64) N.val) (bytes s.val)) ⦄ :=
  SszVector.from_ssz_bytes.spec N _ _ _
    (fun s hs => EthU512.decode_vector.spec s N hN hkn hs) s hs

/-- `ProgressiveList<U512>::from_ssz_bytes`. -/
theorem ProgressiveListEthU512.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.primitive_types.U512.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees
        (fun l : libssz_types.progressive_list.ProgressiveList
            libssz_codec.primitive_types.U512 =>
          .seq (l.val.map (fun x => .bytes (uintBytes 64 (limbsValue x.val)))))
        r (deserialize (.progressiveList (.byteVector 64) none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => EthU512.vec_from_ssz_bytes.spec s hs) s hs

/-! ## Roots of the `ethereum_types`

The root theorems below assume a lawful hasher: `Lawful inst h` says that its pair and layer
methods compute EthLib's `combine`. -/

section Roots

variable {H : Type} (inst : libssz_merkle.Sha256Hasher H) (h : H) (hl : Lawful inst h)

/-- The bytes that `basic_items_bytes` lays out for integers of `K` limbs written as `M` bytes
each, which keep the default `ssz_fixed_slice_to_vec`: the little-endian bytes of each item. -/
theorem limbs_items_bytes {K : Std.Usize}
    (EI : libssz_codec.encode.SszEncode (Std.Array Std.U64 K)) (M : Std.Usize)
    (hfix : EI.is_fixed_size = ok true) (hw : EI.fixed_size = ok M)
    (hdef : EI.ssz_fixed_slice_to_vec =
      libssz_codec.encode.SszEncode.ssz_fixed_slice_to_vec.default EI)
    -- the slice encode appends the little-endian bytes of the items
    (hslice : ∀ (s : Slice (Std.Array Std.U64 K)) (b : alloc.vec.Vec Std.U8),
      b.length + M.val * s.length ≤ Usize.max →
      EI.ssz_append_fixed_slice s b ⦃ b' =>
        bytes b'.val = bytes b.val ++
          concatParts (s.val.map fun x => uintBytes M.val (limbsValue x.val)) ⦄)
    (v : alloc.vec.Vec (Std.Array Std.U64 K)) (hsz : M.val * v.length ≤ Usize.max) :
    libssz_merkle.basic_items_bytes EI (alloc.vec.Vec.deref v) ⦃ out =>
      bytes out.val = concatParts (v.val.map fun x => uintBytes M.val (limbsValue x.val)) ⦄ := by
  unfold libssz_merkle.basic_items_bytes
  simp only [hfix, bind_ok, ↓reduceIte, hdef]
  have h' := Libssz.Proofs.ssz_fixed_slice_to_vec.default.spec EI _ M hw hslice
    (alloc.vec.Vec.deref v) (by simpa [alloc.vec.Vec.deref] using hsz)
  simpa [alloc.vec.Vec.deref] using h'

/-- EthLib encodes integers of `K` limbs as `uint M`, with `M = 8 · K`: the little-endian
bytes of each item. -/
theorem serializeEach_limbs {K : Std.Usize} (M : Std.Usize) (hM : M.val = 8 * K.val)
    (xs : List (Std.Array Std.U64 K)) :
    serializeEach (.uint M.val) (xs.map fun x => .uint (limbsValue x.val)) =
      .ok (xs.map fun x => uintBytes M.val (limbsValue x.val)) :=
  by
  have h' := Libssz.Proofs.serializeEach_uint M.val (xs.map fun x => limbsValue x.val) (by
    simp only [List.mem_map]
    rintro _ ⟨x, _, rfl⟩
    have := limbsValue_lt x.val
    rw [Array.length_eq] at this
    rw [hM, ← Nat.mul_assoc]; exact this)
  rw [List.map_map, List.map_map] at h'
  exact h'

include hl in
/-- **The packed root of `SszList<T, N>` for integers of `K` limbs** and `M = 8 · K ≤ 32`
bytes, which are basic and keep the default `ssz_fixed_slice_to_vec`: EthLib's root for
`List[uint M, N]`, when the list is within its limit and its bytes fit in a `usize`. -/
theorem SszList.limbs_root {K N : Std.Usize}
    (HI : libssz_merkle.HashTreeRoot (Std.Array Std.U64 K))
    (EI : libssz_codec.encode.SszEncode (Std.Array Std.U64 K)) (M : Std.Usize)
    (hM : M.val = 8 * K.val) (hM32 : M.val ≤ 32) (hbasic : HI.is_basic_type = ok true)
    (hfix : EI.is_fixed_size = ok true) (hw : EI.fixed_size = ok M)
    (hdef : EI.ssz_fixed_slice_to_vec =
      libssz_codec.encode.SszEncode.ssz_fixed_slice_to_vec.default EI)
    -- the slice encode appends the little-endian bytes of the items
    (hslice : ∀ (s : Slice (Std.Array Std.U64 K)) (b : alloc.vec.Vec Std.U8),
      b.length + M.val * s.length ≤ Usize.max →
      EI.ssz_append_fixed_slice s b ⦃ b' =>
        bytes b'.val = bytes b.val ++
          concatParts (s.val.map fun x => uintBytes M.val (limbsValue x.val)) ⦄)
    (l : libssz_types.list.SszList (Std.Array Std.U64 K) N) (hlen : l.length ≤ N.val)
    (hsz : M.val * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root HI EI inst l h ⦃ r =>
      hashTreeRoot (.list (.uint M.val) N.val)
        (.seq (l.val.map fun x => .uint (limbsValue x.val))) = .ok (bytes r.val) ⦄ :=
  SszList.basic_root inst h hl HI EI hbasic hfix M hw hM32 (.uint M.val) rfl rfl rfl _ _
    (fun _ => uintBytes_size _ _) l hlen (serializeEach_limbs M hM l.val)
    (limbs_items_bytes EI M hfix hw hdef hslice l hsz)

include hl in
/-- **The packed root of `SszVector<T, N>` for integers of `K` limbs**, as
`SszList.limbs_root`: EthLib's root for `Vector[uint M, N]`, when the vector holds its `N`
items and its bytes fit in a `usize`. -/
theorem SszVector.limbs_root {K N : Std.Usize}
    (HI : libssz_merkle.HashTreeRoot (Std.Array Std.U64 K))
    (EI : libssz_codec.encode.SszEncode (Std.Array Std.U64 K)) (M : Std.Usize)
    (hM : M.val = 8 * K.val) (hM32 : M.val ≤ 32) (hbasic : HI.is_basic_type = ok true)
    (hfix : EI.is_fixed_size = ok true) (hw : EI.fixed_size = ok M)
    (hdef : EI.ssz_fixed_slice_to_vec =
      libssz_codec.encode.SszEncode.ssz_fixed_slice_to_vec.default EI)
    -- the slice encode appends the little-endian bytes of the items
    (hslice : ∀ (s : Slice (Std.Array Std.U64 K)) (b : alloc.vec.Vec Std.U8),
      b.length + M.val * s.length ≤ Usize.max →
      EI.ssz_append_fixed_slice s b ⦃ b' =>
        bytes b'.val = bytes b.val ++
          concatParts (s.val.map fun x => uintBytes M.val (limbsValue x.val)) ⦄)
    (v : libssz_types.vector.SszVector (Std.Array Std.U64 K) N) (hlen : v.length = N.val)
    (hsz : M.val * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root HI EI inst v h
      ⦃ r => hashTreeRoot (.vector (.uint M.val) N.val)
        (.seq (v.val.map fun x => .uint (limbsValue x.val))) = .ok (bytes r.val) ⦄ :=
  SszVector.basic_root inst h hl HI EI hbasic hfix M hw hM32 (.uint M.val) rfl rfl rfl _ _
    (fun _ => uintBytes_size _ _) v hlen (serializeEach_limbs M hM v.val)
    (limbs_items_bytes EI M hfix hw hdef hslice v hsz)

include hl in
/-- **The packed root of `ProgressiveList<T>` for integers of `K` limbs**, as
`SszList.limbs_root`: EthLib's root for `ProgressiveList[uint M]`, when its bytes fit in a
`usize`. -/
theorem ProgressiveList.limbs_root {K : Std.Usize}
    (HI : libssz_merkle.HashTreeRoot (Std.Array Std.U64 K))
    (EI : libssz_codec.encode.SszEncode (Std.Array Std.U64 K)) (M : Std.Usize)
    (hM : M.val = 8 * K.val) (hbasic : HI.is_basic_type = ok true)
    (hfix : EI.is_fixed_size = ok true) (hw : EI.fixed_size = ok M)
    (hdef : EI.ssz_fixed_slice_to_vec =
      libssz_codec.encode.SszEncode.ssz_fixed_slice_to_vec.default EI)
    -- the slice encode appends the little-endian bytes of the items
    (hslice : ∀ (s : Slice (Std.Array Std.U64 K)) (b : alloc.vec.Vec Std.U8),
      b.length + M.val * s.length ≤ Usize.max →
      EI.ssz_append_fixed_slice s b ⦃ b' =>
        bytes b'.val = bytes b.val ++
          concatParts (s.val.map fun x => uintBytes M.val (limbsValue x.val)) ⦄)
    (l : libssz_types.progressive_list.ProgressiveList (Std.Array Std.U64 K))
    (hsz : M.val * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      HI EI inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.uint M.val) none)
        (.seq (l.val.map fun x => .uint (limbsValue x.val))) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.basic_uint inst h hl HI EI hbasic M.val (fun x => limbsValue x.val)
    (fun x => by
      have := limbsValue_lt x.val
      rw [Array.length_eq] at this
      rw [hM, ← Nat.mul_assoc]; exact this) l
    (by rw [basic_items_bytes_eq _ hfix]; exact limbs_items_bytes EI M hfix hw hdef hslice l hsz)
    hsz

include hl in
/-- **`SszList<H32, N>`**: the `hash_tree_root` is EthLib's for
`List[byteVector 4, N]`, one node per item, when the list is within its limit. -/
theorem SszListEthH32.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.ethereum_types.hash.H32 N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.hash.H32.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.byteVector 4) N.val)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_merkle.ethereum_types.hash.H32.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 4) rfl _ _ 0 (Libssz.Merkle.EthH32.rows inst h)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector<H32, N>`**: the `hash_tree_root` is EthLib's for
`Vector[byteVector 4, N]`, one node per item, when the vector holds its `N` items. -/
theorem SszVectorEthH32.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.ethereum_types.hash.H32 N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.hash.H32.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.byteVector 4) N.val)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_merkle.ethereum_types.hash.H32.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 4) rfl _ _ 0 (Libssz.Merkle.EthH32.rows inst h)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList<H32>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[byteVector 4]`, one node per item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListEthH32.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.ethereum_types.hash.H32)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.hash.H32.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.byteVector 4) none)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_merkle.ethereum_types.hash.H32.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.hash.H32.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 4) rfl _ _ 0 (Libssz.Merkle.EthH32.rows inst h)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList<H64, N>`**: the `hash_tree_root` is EthLib's for
`List[byteVector 8, N]`, one node per item, when the list is within its limit. -/
theorem SszListEthH64.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.ethereum_types.hash.H64 N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.hash.H64.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.byteVector 8) N.val)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_merkle.ethereum_types.hash.H64.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 8) rfl _ _ 0 (Libssz.Merkle.EthH64.rows inst h)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector<H64, N>`**: the `hash_tree_root` is EthLib's for
`Vector[byteVector 8, N]`, one node per item, when the vector holds its `N` items. -/
theorem SszVectorEthH64.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.ethereum_types.hash.H64 N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.hash.H64.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.byteVector 8) N.val)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_merkle.ethereum_types.hash.H64.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 8) rfl _ _ 0 (Libssz.Merkle.EthH64.rows inst h)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList<H64>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[byteVector 8]`, one node per item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListEthH64.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.ethereum_types.hash.H64)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.hash.H64.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.byteVector 8) none)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_merkle.ethereum_types.hash.H64.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.hash.H64.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 8) rfl _ _ 0 (Libssz.Merkle.EthH64.rows inst h)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList<H128, N>`**: the `hash_tree_root` is EthLib's for
`List[byteVector 16, N]`, one node per item, when the list is within its limit. -/
theorem SszListEthH128.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.primitive_types.H128 N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.H128.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H128.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.byteVector 16) N.val)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_merkle.primitive_types.H128.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.H128.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 16) rfl _ _ 0 (Libssz.Merkle.EthH128.rows inst h)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector<H128, N>`**: the `hash_tree_root` is EthLib's for
`Vector[byteVector 16, N]`, one node per item, when the vector holds its `N` items. -/
theorem SszVectorEthH128.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.primitive_types.H128 N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.H128.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H128.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.byteVector 16) N.val)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_merkle.primitive_types.H128.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.H128.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 16) rfl _ _ 0 (Libssz.Merkle.EthH128.rows inst h)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList<H128>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[byteVector 16]`, one node per item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListEthH128.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.primitive_types.H128)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.H128.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H128.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.byteVector 16) none)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_merkle.primitive_types.H128.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.H128.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 16) rfl _ _ 0 (Libssz.Merkle.EthH128.rows inst h)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList<H160, N>`**: the `hash_tree_root` is EthLib's for
`List[byteVector 20, N]`, one node per item, when the list is within its limit. -/
theorem SszListEthH160.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.primitive_types.H160 N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.H160.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H160.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.byteVector 20) N.val)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_merkle.primitive_types.H160.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.H160.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 20) rfl _ _ 0 (Libssz.Merkle.EthH160.rows inst h)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector<H160, N>`**: the `hash_tree_root` is EthLib's for
`Vector[byteVector 20, N]`, one node per item, when the vector holds its `N` items. -/
theorem SszVectorEthH160.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.primitive_types.H160 N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.H160.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H160.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.byteVector 20) N.val)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_merkle.primitive_types.H160.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.H160.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 20) rfl _ _ 0 (Libssz.Merkle.EthH160.rows inst h)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList<H160>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[byteVector 20]`, one node per item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListEthH160.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.primitive_types.H160)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.H160.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H160.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.byteVector 20) none)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_merkle.primitive_types.H160.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.H160.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 20) rfl _ _ 0 (Libssz.Merkle.EthH160.rows inst h)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList<H256, N>`**: the `hash_tree_root` is EthLib's for
`List[byteVector 32, N]`, one node per item, when the list is within its limit. -/
theorem SszListEthH256.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.primitive_types.H256 N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.H256.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H256.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.byteVector 32) N.val)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_merkle.primitive_types.H256.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.H256.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 32) rfl _ _ 0 (Libssz.Merkle.EthH256.rows inst h)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector<H256, N>`**: the `hash_tree_root` is EthLib's for
`Vector[byteVector 32, N]`, one node per item, when the vector holds its `N` items. -/
theorem SszVectorEthH256.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.primitive_types.H256 N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.H256.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H256.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.byteVector 32) N.val)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_merkle.primitive_types.H256.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.H256.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 32) rfl _ _ 0 (Libssz.Merkle.EthH256.rows inst h)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList<H256>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[byteVector 32]`, one node per item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListEthH256.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.primitive_types.H256)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.H256.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H256.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.byteVector 32) none)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_merkle.primitive_types.H256.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.H256.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 32) rfl _ _ 0 (Libssz.Merkle.EthH256.rows inst h)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList<H264, N>`**: the `hash_tree_root` is EthLib's for
`List[byteVector 33, N]`, one node per item, when the list is within its limit. -/
theorem SszListEthH264.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.ethereum_types.hash.H264 N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.hash.H264.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.byteVector 33) N.val)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_merkle.ethereum_types.hash.H264.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 33) rfl _ _ 0 (Libssz.Merkle.EthH264.rows inst h hl)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector<H264, N>`**: the `hash_tree_root` is EthLib's for
`Vector[byteVector 33, N]`, one node per item, when the vector holds its `N` items. -/
theorem SszVectorEthH264.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.ethereum_types.hash.H264 N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.hash.H264.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.byteVector 33) N.val)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_merkle.ethereum_types.hash.H264.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 33) rfl _ _ 0 (Libssz.Merkle.EthH264.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList<H264>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[byteVector 33]`, one node per item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListEthH264.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.ethereum_types.hash.H264)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.hash.H264.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.byteVector 33) none)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_merkle.ethereum_types.hash.H264.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.hash.H264.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 33) rfl _ _ 0 (Libssz.Merkle.EthH264.rows inst h hl)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList<H512, N>`**: the `hash_tree_root` is EthLib's for
`List[byteVector 64, N]`, one node per item, when the list is within its limit. -/
theorem SszListEthH512.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.primitive_types.H512 N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.H512.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H512.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.byteVector 64) N.val)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_merkle.primitive_types.H512.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.H512.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 64) rfl _ _ 0 (Libssz.Merkle.EthH512.rows inst h hl)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector<H512, N>`**: the `hash_tree_root` is EthLib's for
`Vector[byteVector 64, N]`, one node per item, when the vector holds its `N` items. -/
theorem SszVectorEthH512.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.primitive_types.H512 N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.H512.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H512.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.byteVector 64) N.val)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_merkle.primitive_types.H512.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.H512.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 64) rfl _ _ 0 (Libssz.Merkle.EthH512.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList<H512>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[byteVector 64]`, one node per item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListEthH512.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.primitive_types.H512)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.H512.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.H512.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.byteVector 64) none)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_merkle.primitive_types.H512.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.H512.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 64) rfl _ _ 0 (Libssz.Merkle.EthH512.rows inst h hl)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList<H520, N>`**: the `hash_tree_root` is EthLib's for
`List[byteVector 65, N]`, one node per item, when the list is within its limit. -/
theorem SszListEthH520.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.ethereum_types.hash.H520 N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.hash.H520.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.byteVector 65) N.val)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_merkle.ethereum_types.hash.H520.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 65) rfl _ _ 0 (Libssz.Merkle.EthH520.rows inst h hl)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector<H520, N>`**: the `hash_tree_root` is EthLib's for
`Vector[byteVector 65, N]`, one node per item, when the vector holds its `N` items. -/
theorem SszVectorEthH520.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.ethereum_types.hash.H520 N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.hash.H520.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.byteVector 65) N.val)
        (.seq (v.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_merkle.ethereum_types.hash.H520.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 65) rfl _ _ 0 (Libssz.Merkle.EthH520.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList<H520>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[byteVector 65]`, one node per item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListEthH520.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.ethereum_types.hash.H520)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.hash.H520.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.byteVector 65) none)
        (.seq (l.val.map (fun a => .bytes (bytes a.val)))) =
          .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_merkle.ethereum_types.hash.H520.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.hash.H520.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 65) rfl _ _ 0 (Libssz.Merkle.EthH520.rows inst h hl)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList<U64, N>`**: the `hash_tree_root` is EthLib's for
`List[uint64, N]`, the items packed, when the list is within its limit
and its `8 · len` bytes fit in a `usize`. -/
theorem SszListEthU64.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.ethereum_types.uint.U64 N)
    (hlen : l.length ≤ N.val)
    (hsz : 8 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.uint.U64.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list Desc.uint64 N.val)
        (.seq (l.val.map (fun x => .uint (limbsValue x.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszList.limbs_root inst h hl
    libssz_merkle.ethereum_types.uint.U64.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode
    8#usize (by rfl) (by decide) rfl rfl rfl rfl
    (fun s b hb => Libssz.Proofs.EthU64.ssz_append_fixed_slice.spec s b hb) l hlen hsz

include hl in
/-- **`SszVector<U64, N>`**: the `hash_tree_root` is EthLib's for
`Vector[uint64, N]`, the items packed, when the vector holds its `N` items
and its `8 · len` bytes fit in a `usize`. -/
theorem SszVectorEthU64.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.ethereum_types.uint.U64 N)
    (hlen : v.length = N.val)
    (hsz : 8 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.uint.U64.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector Desc.uint64 N.val)
        (.seq (v.val.map (fun x => .uint (limbsValue x.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszVector.limbs_root inst h hl
    libssz_merkle.ethereum_types.uint.U64.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode
    8#usize (by rfl) (by decide) rfl rfl rfl rfl
    (fun s b hb => Libssz.Proofs.EthU64.ssz_append_fixed_slice.spec s b hb) v hlen hsz

include hl in
/-- **`ProgressiveList<U64>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[uint64]`, the items packed, when their `8 · len` bytes fit in a `usize`. -/
theorem ProgressiveListEthU64.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.ethereum_types.uint.U64)
    (hsz : 8 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.ethereum_types.uint.U64.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList Desc.uint64 none)
        (.seq (l.val.map (fun x => .uint (limbsValue x.val)))) =
          .ok (bytes r.val) ⦄ :=
  ProgressiveList.limbs_root inst h hl
    libssz_merkle.ethereum_types.uint.U64.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.ethereum_types.uint.U64.Insts.LibsszEncodeSszEncode
    8#usize (by rfl) rfl rfl rfl rfl
    (fun s b hb => Libssz.Proofs.EthU64.ssz_append_fixed_slice.spec s b hb) l hsz

include hl in
/-- **`SszList<U128, N>`**: the `hash_tree_root` is EthLib's for
`List[uint128, N]`, the items packed, when the list is within its limit
and its `16 · len` bytes fit in a `usize`. -/
theorem SszListEthU128.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.primitive_types.U128 N)
    (hlen : l.length ≤ N.val)
    (hsz : 16 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.U128.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.U128.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list Desc.uint128 N.val)
        (.seq (l.val.map (fun x => .uint (limbsValue x.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszList.limbs_root inst h hl
    libssz_merkle.primitive_types.U128.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.U128.Insts.LibsszEncodeSszEncode
    16#usize (by rfl) (by decide) rfl rfl rfl rfl
    (fun s b hb => Libssz.Proofs.EthU128.ssz_append_fixed_slice.spec s b hb) l hlen hsz

include hl in
/-- **`SszVector<U128, N>`**: the `hash_tree_root` is EthLib's for
`Vector[uint128, N]`, the items packed, when the vector holds its `N` items
and its `16 · len` bytes fit in a `usize`. -/
theorem SszVectorEthU128.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.primitive_types.U128 N)
    (hlen : v.length = N.val)
    (hsz : 16 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.U128.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.U128.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector Desc.uint128 N.val)
        (.seq (v.val.map (fun x => .uint (limbsValue x.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszVector.limbs_root inst h hl
    libssz_merkle.primitive_types.U128.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.U128.Insts.LibsszEncodeSszEncode
    16#usize (by rfl) (by decide) rfl rfl rfl rfl
    (fun s b hb => Libssz.Proofs.EthU128.ssz_append_fixed_slice.spec s b hb) v hlen hsz

include hl in
/-- **`ProgressiveList<U128>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[uint128]`, the items packed, when their `16 · len` bytes fit in a `usize`. -/
theorem ProgressiveListEthU128.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.primitive_types.U128)
    (hsz : 16 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.U128.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.U128.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList Desc.uint128 none)
        (.seq (l.val.map (fun x => .uint (limbsValue x.val)))) =
          .ok (bytes r.val) ⦄ :=
  ProgressiveList.limbs_root inst h hl
    libssz_merkle.primitive_types.U128.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.U128.Insts.LibsszEncodeSszEncode
    16#usize (by rfl) rfl rfl rfl rfl
    (fun s b hb => Libssz.Proofs.EthU128.ssz_append_fixed_slice.spec s b hb) l hsz

include hl in
/-- **`SszList<U256, N>`**: the `hash_tree_root` is EthLib's for
`List[uint256, N]`, the items packed, when the list is within its limit
and its `32 · len` bytes fit in a `usize`. -/
theorem SszListEthU256.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.primitive_types.U256 N)
    (hlen : l.length ≤ N.val)
    (hsz : 32 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.U256.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.U256.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list Desc.uint256 N.val)
        (.seq (l.val.map (fun x => .uint (limbsValue x.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszList.limbs_root inst h hl
    libssz_merkle.primitive_types.U256.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.U256.Insts.LibsszEncodeSszEncode
    32#usize (by rfl) (by decide) rfl rfl rfl rfl
    (fun s b hb => Libssz.Proofs.EthU256.ssz_append_fixed_slice.spec s b hb) l hlen hsz

include hl in
/-- **`SszVector<U256, N>`**: the `hash_tree_root` is EthLib's for
`Vector[uint256, N]`, the items packed, when the vector holds its `N` items
and its `32 · len` bytes fit in a `usize`. -/
theorem SszVectorEthU256.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.primitive_types.U256 N)
    (hlen : v.length = N.val)
    (hsz : 32 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.U256.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.U256.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector Desc.uint256 N.val)
        (.seq (v.val.map (fun x => .uint (limbsValue x.val)))) =
          .ok (bytes r.val) ⦄ :=
  SszVector.limbs_root inst h hl
    libssz_merkle.primitive_types.U256.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.U256.Insts.LibsszEncodeSszEncode
    32#usize (by rfl) (by decide) rfl rfl rfl rfl
    (fun s b hb => Libssz.Proofs.EthU256.ssz_append_fixed_slice.spec s b hb) v hlen hsz

include hl in
/-- **`ProgressiveList<U256>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[uint256]`, the items packed, when their `32 · len` bytes fit in a `usize`. -/
theorem ProgressiveListEthU256.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.primitive_types.U256)
    (hsz : 32 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.U256.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.U256.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList Desc.uint256 none)
        (.seq (l.val.map (fun x => .uint (limbsValue x.val)))) =
          .ok (bytes r.val) ⦄ :=
  ProgressiveList.limbs_root inst h hl
    libssz_merkle.primitive_types.U256.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.U256.Insts.LibsszEncodeSszEncode
    32#usize (by rfl) rfl rfl rfl rfl
    (fun s b hb => Libssz.Proofs.EthU256.ssz_append_fixed_slice.spec s b hb) l hsz

include hl in
/-- **`SszList<U512, N>`**: the `hash_tree_root` is EthLib's for
`List[byteVector 64, N]`, one node per item, when the list is within its limit. -/
theorem SszListEthU512.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_codec.primitive_types.U512 N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.U512.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.U512.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.byteVector 64) N.val)
        (.seq (l.val.map (fun x => .bytes (uintBytes 64 (limbsValue x.val))))) =
          .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_merkle.primitive_types.U512.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.U512.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 64) rfl _ _ 0 (Libssz.Merkle.EthU512.rows inst h hl)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector<U512, N>`**: the `hash_tree_root` is EthLib's for
`Vector[byteVector 64, N]`, one node per item, when the vector holds its `N` items. -/
theorem SszVectorEthU512.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_codec.primitive_types.U512 N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.U512.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.U512.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.byteVector 64) N.val)
        (.seq (v.val.map (fun x => .bytes (uintBytes 64 (limbsValue x.val))))) =
          .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_merkle.primitive_types.U512.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.U512.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 64) rfl _ _ 0 (Libssz.Merkle.EthU512.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList<U512>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[byteVector 64]`, one node per item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListEthU512.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList libssz_codec.primitive_types.U512)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.primitive_types.U512.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.primitive_types.U512.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.byteVector 64) none)
        (.seq (l.val.map (fun x => .bytes (uintBytes 64 (limbsValue x.val))))) =
          .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_merkle.primitive_types.U512.Insts.Libssz_merkleHashTreeRoot
    libssz_codec.primitive_types.U512.Insts.LibsszEncodeSszEncode
    rfl (.byteVector 64) rfl _ _ 0 (Libssz.Merkle.EthU512.rows inst h hl)
    l (fun _ _ => trivial) hcap

end Roots

end Libssz.SszTypes
