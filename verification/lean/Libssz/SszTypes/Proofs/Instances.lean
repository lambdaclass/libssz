module
public import Libssz.SszTypes.Proofs.PayloadCodec
public import Libssz.SszTypes.Proofs.Progressive
@[expose] public section

/-!
# More item types for lists, vectors and `Vec`

The generic theorems of `Codec.lean`, `Roots.lean`, `Progressive.lean` and `Vecs.lean`, applied
to the item types that had no theorem yet:

* encode of `SszList`, `SszVector` and `ProgressiveList` of `bool`, `u16`, `u32` and `u128`,
  and of any fixed-size item whose slice encode appends the item encodings, such as the
  containers the macro derives (`Withdrawal`);
* `hash_tree_root` of `SszList` and `SszVector` of `bool`, `u16`, `u32` and `u128`;
* `hash_tree_root` of `Vec<T>` for `bool` and `u8` to `u128` (`u64` is in `Vecs.lean`).
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Ssz
open Libssz.Proofs
open Libssz.Merkle

namespace Libssz.SszTypes

/-! ## Encode of `SszList` -/

/-- `SszList<bool, N>::ssz_append` appends the EthLib encoding of a list within its limit. -/
theorem SszListBool.ssz_append.spec {N : Std.Usize} (l : libssz_types.list.SszList Bool N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : l.length < 2 ^ 32)
    (hb : buf.length + l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.Bool.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list .bool N.val) (.seq (l.val.map .bool)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
  exact Bool.encode_list.spec l buf N.val hl hsz hb

/-- `SszList<u16, N>::ssz_append` appends the EthLib encoding of a list within its limit. -/
theorem SszListU16.ssz_append.spec {N : Std.Usize} (l : libssz_types.list.SszList Std.U16 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 2 * l.length < 2 ^ 32)
    (hb : buf.length + 2 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U16.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list Desc.uint16 N.val) (.seq (l.val.map fun x => .uint x.val)) =
          .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
  exact U16.encode_list.spec l buf N.val hl hsz hb

/-- `SszList<u32, N>::ssz_append` appends the EthLib encoding of a list within its limit. -/
theorem SszListU32.ssz_append.spec {N : Std.Usize} (l : libssz_types.list.SszList Std.U32 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 4 * l.length < 2 ^ 32)
    (hb : buf.length + 4 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U32.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list Desc.uint32 N.val) (.seq (l.val.map fun x => .uint x.val)) =
          .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
  exact U32.encode_list.spec l buf N.val hl hsz hb

/-- `SszList<u128, N>::ssz_append` appends the EthLib encoding of a list within its limit. -/
theorem SszListU128.ssz_append.spec {N : Std.Usize} (l : libssz_types.list.SszList Std.U128 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 16 * l.length < 2 ^ 32)
    (hb : buf.length + 16 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U128.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list Desc.uint128 N.val) (.seq (l.val.map fun x => .uint x.val)) =
          .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
  exact U128.encode_list.spec l buf N.val hl hsz hb

/-- `SszList<T, N>::ssz_append` appends the EthLib encoding of a list within its limit, for any
fixed-size `T` whose slice encode appends the `w`-byte encodings of the items, where EthLib
encodes each item as that encoding. -/
theorem SszList.ssz_append_fixed.spec {T : Type} {N : Std.Usize}
    (inst : libssz_codec.encode.SszEncode T)
    (encOf : T → Bytes) (d : Desc) (toV : T → Value) (w : Nat) (hd : d.isFixed = true)
    (hfix : inst.is_fixed_size = ok true) (hw : ∀ x, (encOf x).size = w)
    (hslice : ∀ (s : Slice T) (b : alloc.vec.Vec Std.U8),
      b.length + w * s.length ≤ Usize.max →
      inst.ssz_append_fixed_slice s b ⦃ b' =>
        bytes b'.val = bytes b.val ++ concatParts (s.val.map encOf) ⦄)
    (hser : ∀ x, serialize d (toV x) = .ok (encOf x))
    (l : libssz_types.list.SszList T N) (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val)
    (hsz : w * l.length < 2 ^ 32) (hb : buf.length + w * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append inst l buf ⦃ buf' =>
      ∃ enc, serialize (.list d N.val) (.seq (l.val.map toV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
  exact encode_fixed_list.spec inst encOf d toV w hd hfix hw hslice hser l buf N.val hl hsz hb

/-- **`SszList<Withdrawal, N>`**: `ssz_append` appends the EthLib encoding of a list of
withdrawals within its limit. -/
theorem SszListWithdrawal.ssz_append.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.Withdrawal N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 44 * l.length < 2 ^ 32)
    (hb : buf.length + 44 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.container wdNames wdFields) N.val) (.seq (l.val.map wdV)) =
          .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ :=
  SszList.ssz_append_fixed.spec _ wdEnc _ wdV 44 rfl Withdrawal.is_fixed_size wdEnc_size
    (fun s b h => Withdrawal.ssz_append_fixed_slice.spec s b h) Withdrawal.ethlib_encode
    l buf hl hsz hb

/-! ## Encode of `SszVector` -/

/-- `SszVector<bool, N>::ssz_append` appends the EthLib encoding of a vector that holds its
`N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorBool.ssz_append.spec {N : Std.Usize} (v : libssz_types.vector.SszVector Bool N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : v.length < 2 ^ 32)
    (hb : buf.length + v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.Bool.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector .bool N.val) (.seq (v.val.map .bool)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
  refine WP.spec_mono (Bool.encode_list.spec v buf N.val hl.le hsz hb) ?_
  rintro buf' ⟨enc, he, hb'⟩
  exact ⟨enc, by rw [serialize_vector_eq_list _ _ _ (by simpa using hl)]; exact he, hb'⟩

/-- `SszVector<u16, N>::ssz_append` appends the EthLib encoding of a vector that holds its
`N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorU16.ssz_append.spec {N : Std.Usize} (v : libssz_types.vector.SszVector Std.U16 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 2 * v.length < 2 ^ 32)
    (hb : buf.length + 2 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U16.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector Desc.uint16 N.val) (.seq (v.val.map fun x => .uint x.val)) =
          .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
  refine WP.spec_mono (U16.encode_list.spec v buf N.val hl.le hsz hb) ?_
  rintro buf' ⟨enc, he, hb'⟩
  exact ⟨enc, by rw [serialize_vector_eq_list _ _ _ (by simpa using hl)]; exact he, hb'⟩

/-- `SszVector<u32, N>::ssz_append` appends the EthLib encoding of a vector that holds its
`N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorU32.ssz_append.spec {N : Std.Usize} (v : libssz_types.vector.SszVector Std.U32 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 4 * v.length < 2 ^ 32)
    (hb : buf.length + 4 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U32.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector Desc.uint32 N.val) (.seq (v.val.map fun x => .uint x.val)) =
          .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
  refine WP.spec_mono (U32.encode_list.spec v buf N.val hl.le hsz hb) ?_
  rintro buf' ⟨enc, he, hb'⟩
  exact ⟨enc, by rw [serialize_vector_eq_list _ _ _ (by simpa using hl)]; exact he, hb'⟩

/-- `SszVector<u128, N>::ssz_append` appends the EthLib encoding of a vector that holds its
`N` items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorU128.ssz_append.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector Std.U128 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 16 * v.length < 2 ^ 32)
    (hb : buf.length + 16 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U128.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector Desc.uint128 N.val) (.seq (v.val.map fun x => .uint x.val)) =
          .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
  refine WP.spec_mono (U128.encode_list.spec v buf N.val hl.le hsz hb) ?_
  rintro buf' ⟨enc, he, hb'⟩
  exact ⟨enc, by rw [serialize_vector_eq_list _ _ _ (by simpa using hl)]; exact he, hb'⟩

/-- `SszVector<T, N>::ssz_append` appends the EthLib encoding of a vector that holds its `N`
items, for any fixed-size `T` whose slice encode appends the `w`-byte EthLib encodings of the
items.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVector.ssz_append_fixed.spec {T : Type} {N : Std.Usize}
    (inst : libssz_codec.encode.SszEncode T)
    (encOf : T → Bytes) (d : Desc) (toV : T → Value) (w : Nat) (hd : d.isFixed = true)
    (hfix : inst.is_fixed_size = ok true) (hw : ∀ x, (encOf x).size = w)
    (hslice : ∀ (s : Slice T) (b : alloc.vec.Vec Std.U8),
      b.length + w * s.length ≤ Usize.max →
      inst.ssz_append_fixed_slice s b ⦃ b' =>
        bytes b'.val = bytes b.val ++ concatParts (s.val.map encOf) ⦄)
    (hser : ∀ x, serialize d (toV x) = .ok (encOf x))
    (v : libssz_types.vector.SszVector T N) (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val)
    (hsz : w * v.length < 2 ^ 32) (hb : buf.length + w * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append inst v buf ⦃ buf' =>
      ∃ enc, serialize (.vector d N.val) (.seq (v.val.map toV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
  refine WP.spec_mono
    (encode_fixed_list.spec inst encOf d toV w hd hfix hw hslice hser v buf N.val hl.le hsz hb) ?_
  rintro buf' ⟨enc, he, hb'⟩
  exact ⟨enc, by rw [serialize_vector_eq_list _ _ _ (by simpa using hl)]; exact he, hb'⟩

/-! ## Encode of `ProgressiveList` -/

/-- `ProgressiveList<bool>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListBool.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList Bool) (buf : alloc.vec.Vec Std.U8)
    (hsz : l.length < 2 ^ 32) (hb : buf.length + l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.Bool.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList .bool none) (.seq (l.val.map .bool)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
  refine WP.spec_mono (Bool.encode_list.spec l buf l.length le_rfl hsz hb) ?_
  rintro buf' ⟨enc, he, hb'⟩
  exact ⟨enc, by rw [serialize_progressiveList_eq_list, List.length_map]; exact he, hb'⟩

/-- `ProgressiveList<u16>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListU16.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList Std.U16) (buf : alloc.vec.Vec Std.U8)
    (hsz : 2 * l.length < 2 ^ 32) (hb : buf.length + 2 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U16.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList Desc.uint16 none)
          (.seq (l.val.map fun x => .uint x.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
  refine WP.spec_mono (U16.encode_list.spec l buf l.length le_rfl hsz hb) ?_
  rintro buf' ⟨enc, he, hb'⟩
  exact ⟨enc, by rw [serialize_progressiveList_eq_list, List.length_map]; exact he, hb'⟩

/-- `ProgressiveList<u32>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListU32.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList Std.U32) (buf : alloc.vec.Vec Std.U8)
    (hsz : 4 * l.length < 2 ^ 32) (hb : buf.length + 4 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U32.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList Desc.uint32 none)
          (.seq (l.val.map fun x => .uint x.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
  refine WP.spec_mono (U32.encode_list.spec l buf l.length le_rfl hsz hb) ?_
  rintro buf' ⟨enc, he, hb'⟩
  exact ⟨enc, by rw [serialize_progressiveList_eq_list, List.length_map]; exact he, hb'⟩

/-- `ProgressiveList<u128>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListU128.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList Std.U128) (buf : alloc.vec.Vec Std.U8)
    (hsz : 16 * l.length < 2 ^ 32) (hb : buf.length + 16 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U128.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList Desc.uint128 none)
          (.seq (l.val.map fun x => .uint x.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
  refine WP.spec_mono (U128.encode_list.spec l buf l.length le_rfl hsz hb) ?_
  rintro buf' ⟨enc, he, hb'⟩
  exact ⟨enc, by rw [serialize_progressiveList_eq_list, List.length_map]; exact he, hb'⟩

/-- `ProgressiveList<T>::ssz_append` appends the EthLib encoding, for any fixed-size `T` whose
slice encode appends the `w`-byte EthLib encodings of the items. -/
theorem ProgressiveList.ssz_append_fixed.spec {T : Type}
    (inst : libssz_codec.encode.SszEncode T)
    (encOf : T → Bytes) (d : Desc) (toV : T → Value) (w : Nat) (hd : d.isFixed = true)
    (hfix : inst.is_fixed_size = ok true) (hw : ∀ x, (encOf x).size = w)
    (hslice : ∀ (s : Slice T) (b : alloc.vec.Vec Std.U8),
      b.length + w * s.length ≤ Usize.max →
      inst.ssz_append_fixed_slice s b ⦃ b' =>
        bytes b'.val = bytes b.val ++ concatParts (s.val.map encOf) ⦄)
    (hser : ∀ x, serialize d (toV x) = .ok (encOf x))
    (l : libssz_types.progressive_list.ProgressiveList T) (buf : alloc.vec.Vec Std.U8)
    (hsz : w * l.length < 2 ^ 32) (hb : buf.length + w * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      inst l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList d none) (.seq (l.val.map toV)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
  refine WP.spec_mono
    (encode_fixed_list.spec inst encOf d toV w hd hfix hw hslice hser l buf l.length le_rfl
      hsz hb) ?_
  rintro buf' ⟨enc, he, hb'⟩
  exact ⟨enc, by rw [serialize_progressiveList_eq_list, List.length_map]; exact he, hb'⟩

/-! ## Roots -/

section Roots

/-! The root theorems below assume a lawful hasher: `Lawful inst h` says that its pair and
layer methods compute EthLib's `combine`. -/

variable {H : Type} (inst : libssz_merkle.Sha256Hasher H) (h : H) (hl : Lawful inst h)

/-- What `basic_items_bytes` writes for `w`-byte integers, from the codec's
`ssz_fixed_slice_to_vec` theorem of the type. -/
private theorem uint_items_bytes {T : Type} (EI : libssz_codec.encode.SszEncode T)
    (hfix : EI.is_fixed_size = ok true) (w : Nat) (f : T → Nat) (items : Slice T)
    (hvec : EI.ssz_fixed_slice_to_vec items ⦃ out =>
      bytes out.val = concatParts (items.val.map fun x => uintBytes w (f x)) ⦄) :
    libssz_merkle.basic_items_bytes EI items ⦃ out =>
      bytes out.val = concatParts (items.val.map fun x => uintBytes w (f x)) ⦄ := by
  unfold libssz_merkle.basic_items_bytes
  simp only [hfix, bind_ok, ↓reduceIte]
  exact hvec

/-- What `basic_items_bytes` writes for `bool`: one byte `0` or `1` per item. -/
private theorem bool_items_bytes (items : Slice Bool) :
    libssz_merkle.basic_items_bytes libssz_codec.Bool.Insts.LibsszEncodeSszEncode items ⦃ out =>
      bytes out.val = concatParts (items.val.map boolByte) ⦄ := by
  unfold libssz_merkle.basic_items_bytes
  simp only [libssz_codec.Bool.Insts.LibsszEncodeSszEncode.is_fixed_size, bind_ok, ↓reduceIte]
  simp only [libssz_codec.Bool.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok]
  step as ⟨ i2, hi2 ⟩
  unfold libssz_codec.Bool.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice
  simp only [step_simps, alloc.vec.Vec.reserve, bind_ok]
  apply WP.spec_mono (Bool.encode_loop.spec items
    (alloc.vec.Vec.with_capacity U8 i2) 0#usize (by simp)
    (by
      have hw : (alloc.vec.Vec.with_capacity U8 i2).val = [] := by
        simp [alloc.vec.Vec.with_capacity]
      rw [alloc.vec.Vec.length, hw]
      simp))
  intro buf' hbuf'
  rw [hbuf']
  simp [alloc.vec.Vec.with_capacity, bytes]

include hl in
/-- The basic path of `SszList<T, N>` for items that EthLib encodes as `encOf`, `k` bytes each:
EthLib's root for `List[elem, N]`. -/
private theorem SszList.basic_root {T : Type} {N : Std.Usize}
    (HI : libssz_merkle.HashTreeRoot T) (EI : libssz_codec.encode.SszEncode T)
    (hbasic : HI.is_basic_type = ok true) (hfix : EI.is_fixed_size = ok true)
    (k : Std.Usize) (hk : EI.fixed_size = ok k) (hk32 : k.val ≤ 32)
    (elem : Desc) (he : elem.isBasic = true) (hn : elem.nesting = 1)
    (hil : elem.itemLength = k.val) (toV : T → Value) (encOf : T → Bytes)
    (hw : ∀ x, (encOf x).size = k.val)
    (l : libssz_types.list.SszList T N) (hlen : l.length ≤ N.val)
    (hser : serializeEach elem (l.val.map toV) = .ok (l.val.map encOf))
    (hbytes : libssz_merkle.basic_items_bytes EI (alloc.vec.Vec.deref l)
      ⦃ out => bytes out.val = concatParts (l.val.map encOf) ⦄) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root HI EI inst l h ⦃ r =>
      hashTreeRoot (.list elem N.val) (.seq (l.val.map toV)) = .ok (bytes r.val) ⦄ := by
  set C := concatParts (l.val.map encOf) with hC
  have hCs : C.size = l.length * k.val := by
    rw [hC, concatParts_size k.val _ (by
      intro p hp
      obtain ⟨ x, _, rfl ⟩ := List.mem_map.mp hp
      exact hw x), List.length_map]
  apply WP.spec_mono (SszList.basic_rust inst h hl HI EI hbasic k hk l C
    (by rw [basic_items_bytes_eq _ hfix]; exact hbytes) hk32
    (by rw [hCs]; exact Nat.mul_le_mul_right _ hlen))
  intro r hr
  rw [hashTreeRoot_list_basic elem he hn N.val _ _ (by simpa using hlen) hser,
    packElements_concat, ← hC, List.length_map, hil]
  exact hr

include hl in
/-- The basic path of `SszVector<T, N>`, as `SszList.basic_root`: EthLib's root for
`Vector[elem, N]`. -/
private theorem SszVector.basic_root {T : Type} {N : Std.Usize}
    (HI : libssz_merkle.HashTreeRoot T) (EI : libssz_codec.encode.SszEncode T)
    (hbasic : HI.is_basic_type = ok true) (hfix : EI.is_fixed_size = ok true)
    (k : Std.Usize) (hk : EI.fixed_size = ok k) (hk32 : k.val ≤ 32)
    (elem : Desc) (he : elem.isBasic = true) (hn : elem.nesting = 1)
    (hil : elem.itemLength = k.val) (toV : T → Value) (encOf : T → Bytes)
    (hw : ∀ x, (encOf x).size = k.val)
    (v : libssz_types.vector.SszVector T N) (hlen : v.length = N.val)
    (hser : serializeEach elem (v.val.map toV) = .ok (v.val.map encOf))
    (hbytes : libssz_merkle.basic_items_bytes EI (alloc.vec.Vec.deref v)
      ⦃ out => bytes out.val = concatParts (v.val.map encOf) ⦄) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root HI EI inst v h
      ⦃ r =>
        hashTreeRoot (.vector elem N.val) (.seq (v.val.map toV)) = .ok (bytes r.val) ⦄ := by
  set C := concatParts (v.val.map encOf) with hC
  have hCs : C.size = v.length * k.val := by
    rw [hC, concatParts_size k.val _ (by
      intro p hp
      obtain ⟨ x, _, rfl ⟩ := List.mem_map.mp hp
      exact hw x), List.length_map]
  apply WP.spec_mono (SszVector.basic_rust inst h hl HI EI hbasic k hk v C
    (by rw [basic_items_bytes_eq _ hfix]; exact hbytes) hk32 (by rw [hCs, hlen]))
  intro r hr
  rw [hashTreeRoot_vector_basic elem he hn N.val _ _ (by simpa using hlen) hser,
    packElements_concat, ← hC, hil]
  exact hr

/-- EthLib encodes `w`-byte integers as their `w` little-endian bytes. -/
private theorem serializeEach_uintOf {T : Type} (w : Nat) (f : T → Nat)
    (hf : ∀ x, f x < 2 ^ (8 * w)) (xs : List T) :
    serializeEach (.uint w) (xs.map fun x => .uint (f x)) =
      .ok (xs.map fun x => uintBytes w (f x)) := by
  have h := serializeEach_uint w (xs.map f) (by
    intro n hn
    obtain ⟨ x, _, rfl ⟩ := List.mem_map.mp hn
    exact hf x)
  rw [List.map_map, List.map_map] at h
  exact h

include hl in
/-- **`SszList<bool, N>`**: the `hash_tree_root` is EthLib's for `List[boolean, N]`, if the list
has at most `N` items (the type guarantees it). -/
theorem SszListBool.hash_tree_root.spec {N : Std.Usize} (l : libssz_types.list.SszList Bool N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.Bool.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.Bool.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list .bool N.val) (.seq (l.val.map .bool)) = .ok (bytes r.val) ⦄ :=
  SszList.basic_root inst h hl _ _ rfl rfl 1#usize rfl (by decide) .bool rfl rfl rfl .bool
    boolByte (fun b => by cases b <;> rfl) l hlen (serializeEach_bool l.val)
    (by simpa [alloc.vec.Vec.deref] using bool_items_bytes (alloc.vec.Vec.deref l))

include hl in
/-- **`SszList<u16, N>`**: EthLib's root for `List[uint16, N]`. It requires that the list has
at most `N` items (the type guarantees it) and that its `2 · length` bytes fit in a `usize`, as
they do for any list in memory. -/
theorem SszListU16.hash_tree_root.spec {N : Std.Usize} (l : libssz_types.list.SszList Std.U16 N)
    (hlen : l.length ≤ N.val) (hmem : 2 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.U16.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.U16.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list Desc.uint16 N.val) (.seq (l.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  have hv := U16.fixed_slice_to_vec.spec (alloc.vec.Vec.deref l)
    (by simp [alloc.vec.Vec.deref]; omega)
  have hb := uint_items_bytes libssz_codec.U16.Insts.LibsszEncodeSszEncode rfl 2
    (fun x : Std.U16 => x.val) (alloc.vec.Vec.deref l) hv
  rw [show (alloc.vec.Vec.deref l).val = l.val by simp [alloc.vec.Vec.deref]] at hb
  exact SszList.basic_root inst h hl _ _ rfl rfl 2#usize rfl (by decide) (.uint 2) rfl rfl rfl
    (fun x : Std.U16 => Value.uint x.val) (fun x : Std.U16 => uintBytes 2 x.val)
    (fun x => uintBytes_size 2 x.val) l hlen
    (serializeEach_uintOf 2 (fun x : Std.U16 => x.val) (fun x => by scalar_tac) l.val)
    hb

include hl in
/-- **`SszList<u32, N>`**: EthLib's root for `List[uint32, N]`. It requires that the list has
at most `N` items (the type guarantees it) and that its `4 · length` bytes fit in a `usize`, as
they do for any list in memory. -/
theorem SszListU32.hash_tree_root.spec {N : Std.Usize} (l : libssz_types.list.SszList Std.U32 N)
    (hlen : l.length ≤ N.val) (hmem : 4 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.U32.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.U32.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list Desc.uint32 N.val) (.seq (l.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  have hv := U32.fixed_slice_to_vec.spec (alloc.vec.Vec.deref l)
    (by simp [alloc.vec.Vec.deref]; omega)
  have hb := uint_items_bytes libssz_codec.U32.Insts.LibsszEncodeSszEncode rfl 4
    (fun x : Std.U32 => x.val) (alloc.vec.Vec.deref l) hv
  rw [show (alloc.vec.Vec.deref l).val = l.val by simp [alloc.vec.Vec.deref]] at hb
  exact SszList.basic_root inst h hl _ _ rfl rfl 4#usize rfl (by decide) (.uint 4) rfl rfl rfl
    (fun x : Std.U32 => Value.uint x.val) (fun x : Std.U32 => uintBytes 4 x.val)
    (fun x => uintBytes_size 4 x.val) l hlen
    (serializeEach_uintOf 4 (fun x : Std.U32 => x.val) (fun x => by scalar_tac) l.val)
    hb

include hl in
/-- **`SszList<u128, N>`**: EthLib's root for `List[uint128, N]`. It requires that the list has
at most `N` items (the type guarantees it) and that its `16 · length` bytes fit in a `usize`, as
they do for any list in memory. -/
theorem SszListU128.hash_tree_root.spec {N : Std.Usize} (l : libssz_types.list.SszList Std.U128 N)
    (hlen : l.length ≤ N.val) (hmem : 16 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.U128.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.U128.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list Desc.uint128 N.val) (.seq (l.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  have hv := U128.fixed_slice_to_vec.spec (alloc.vec.Vec.deref l)
    (by simp [alloc.vec.Vec.deref]; omega)
  have hb := uint_items_bytes libssz_codec.U128.Insts.LibsszEncodeSszEncode rfl 16
    (fun x : Std.U128 => x.val) (alloc.vec.Vec.deref l) hv
  rw [show (alloc.vec.Vec.deref l).val = l.val by simp [alloc.vec.Vec.deref]] at hb
  exact SszList.basic_root inst h hl _ _ rfl rfl 16#usize rfl (by decide) (.uint 16) rfl rfl rfl
    (fun x : Std.U128 => Value.uint x.val) (fun x : Std.U128 => uintBytes 16 x.val)
    (fun x => uintBytes_size 16 x.val) l hlen
    (serializeEach_uintOf 16 (fun x : Std.U128 => x.val) (fun x => by scalar_tac) l.val)
    hb

include hl in
/-- **`SszVector<bool, N>`**: EthLib's root for `Vector[boolean, N]`, if the vector holds its
`N` items (the type guarantees it).
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorBool.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector Bool N) (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.Bool.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.Bool.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector .bool N.val) (.seq (v.val.map .bool)) = .ok (bytes r.val) ⦄ :=
  SszVector.basic_root inst h hl _ _ rfl rfl 1#usize rfl (by decide) .bool rfl rfl rfl .bool
    boolByte (fun b => by cases b <;> rfl) v hlen (serializeEach_bool v.val)
    (by simpa [alloc.vec.Vec.deref] using bool_items_bytes (alloc.vec.Vec.deref v))

include hl in
/-- **`SszVector<u16, N>`**: EthLib's root for `Vector[uint16, N]`. It requires that the
vector holds its `N` items (the type guarantees it) and that its `2 · length` bytes fit in a
`usize`, as they do for any vector in memory.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorU16.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector Std.U16 N)
    (hlen : v.length = N.val) (hmem : 2 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.U16.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.U16.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector Desc.uint16 N.val) (.seq (v.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  have hv := U16.fixed_slice_to_vec.spec (alloc.vec.Vec.deref v)
    (by simp [alloc.vec.Vec.deref]; omega)
  have hb := uint_items_bytes libssz_codec.U16.Insts.LibsszEncodeSszEncode rfl 2
    (fun x : Std.U16 => x.val) (alloc.vec.Vec.deref v) hv
  rw [show (alloc.vec.Vec.deref v).val = v.val by simp [alloc.vec.Vec.deref]] at hb
  exact SszVector.basic_root inst h hl _ _ rfl rfl 2#usize rfl (by decide) (.uint 2) rfl rfl rfl
    (fun x : Std.U16 => Value.uint x.val) (fun x : Std.U16 => uintBytes 2 x.val)
    (fun x => uintBytes_size 2 x.val) v hlen
    (serializeEach_uintOf 2 (fun x : Std.U16 => x.val) (fun x => by scalar_tac) v.val)
    hb

include hl in
/-- **`SszVector<u32, N>`**: EthLib's root for `Vector[uint32, N]`. It requires that the
vector holds its `N` items (the type guarantees it) and that its `4 · length` bytes fit in a
`usize`, as they do for any vector in memory.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorU32.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector Std.U32 N)
    (hlen : v.length = N.val) (hmem : 4 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.U32.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.U32.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector Desc.uint32 N.val) (.seq (v.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  have hv := U32.fixed_slice_to_vec.spec (alloc.vec.Vec.deref v)
    (by simp [alloc.vec.Vec.deref]; omega)
  have hb := uint_items_bytes libssz_codec.U32.Insts.LibsszEncodeSszEncode rfl 4
    (fun x : Std.U32 => x.val) (alloc.vec.Vec.deref v) hv
  rw [show (alloc.vec.Vec.deref v).val = v.val by simp [alloc.vec.Vec.deref]] at hb
  exact SszVector.basic_root inst h hl _ _ rfl rfl 4#usize rfl (by decide) (.uint 4) rfl rfl rfl
    (fun x : Std.U32 => Value.uint x.val) (fun x : Std.U32 => uintBytes 4 x.val)
    (fun x => uintBytes_size 4 x.val) v hlen
    (serializeEach_uintOf 4 (fun x : Std.U32 => x.val) (fun x => by scalar_tac) v.val)
    hb

include hl in
/-- **`SszVector<u128, N>`**: EthLib's root for `Vector[uint128, N]`. It requires that the
vector holds its `N` items (the type guarantees it) and that its `16 · length` bytes fit in a
`usize`, as they do for any vector in memory.
SSZ requires `N > 0`; at `N = 0` the type is illegal, and the result is EthLib's value for
its `Desc`. -/
theorem SszVectorU128.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector Std.U128 N)
    (hlen : v.length = N.val) (hmem : 16 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.U128.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.U128.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector Desc.uint128 N.val) (.seq (v.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  have hv := U128.fixed_slice_to_vec.spec (alloc.vec.Vec.deref v)
    (by simp [alloc.vec.Vec.deref]; omega)
  have hb := uint_items_bytes libssz_codec.U128.Insts.LibsszEncodeSszEncode rfl 16
    (fun x : Std.U128 => x.val) (alloc.vec.Vec.deref v) hv
  rw [show (alloc.vec.Vec.deref v).val = v.val by simp [alloc.vec.Vec.deref]] at hb
  exact SszVector.basic_root inst h hl _ _ rfl rfl 16#usize rfl (by decide) (.uint 16) rfl rfl rfl
    (fun x : Std.U128 => Value.uint x.val) (fun x : Std.U128 => uintBytes 16 x.val)
    (fun x => uintBytes_size 16 x.val) v hlen
    (serializeEach_uintOf 16 (fun x : Std.U128 => x.val) (fun x => by scalar_tac) v.val)
    hb

/-! ## `Vec<T>` of basic items -/

include hl in
/-- The basic path of `Vec<T>` for items that EthLib encodes as `encOf`, `k` bytes each:
EthLib's root for `List[elem, len]`, the list whose limit is its own length. -/
private theorem Vec.basic_root {T : Type}
    (HI : libssz_merkle.HashTreeRoot T) (EI : libssz_codec.encode.SszEncode T)
    (hbasic : HI.is_basic_type = ok true)
    (elem : Desc) (he : elem.isBasic = true) (hn : elem.nesting = 1) (k : Nat)
    (hil : elem.itemLength = k) (toV : T → Value) (encOf : T → Bytes)
    (hw : ∀ x, (encOf x).size = k) (v : alloc.vec.Vec T)
    (hser : serializeEach elem (v.val.map toV) = .ok (v.val.map encOf))
    (hbytes : libssz_merkle.basic_items_bytes EI v.deref
      ⦃ out => bytes out.val = concatParts (v.val.map encOf) ⦄) :
    libssz_merkle.alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root HI EI inst v h
      ⦃ r =>
        hashTreeRoot (.list elem v.length) (.seq (v.val.map toV)) = .ok (bytes r.val) ⦄ := by
  set C := concatParts (v.val.map encOf) with hC
  have hCs : C.size = v.length * k := by
    rw [hC, concatParts_size k _ (by
      intro p hp
      obtain ⟨ x, _, rfl ⟩ := List.mem_map.mp hp
      exact hw x), List.length_map]
  apply WP.spec_mono (vec_basic_root inst h hl HI EI hbasic v C hbytes)
  intro r hr
  rw [hashTreeRoot_list_basic elem he hn v.length _ _ (by simp) hser, packElements_concat, ← hC,
    hil]
  have hcap : chunksForBytes (v.length * k) = (packBytes C).size := by
    simp [chunksForBytes, packBytes, hCs]
  rw [hcap, merkleizeBounded_some_self, merkleizeBounded_none]
  simp only [Except.map, List.length_map]
  rw [hr]

include hl in
/-- **`Vec<bool>`**: the `hash_tree_root` is EthLib's for `List[boolean, len]`, the list whose
limit is its own length (a `Vec` has no limit in its type). A field with a declared limit
needs `SszList`. -/
theorem VecBool.hash_tree_root.spec (v : alloc.vec.Vec Bool) :
    libssz_merkle.alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.Bool.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.Bool.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list .bool v.length) (.seq (v.val.map .bool)) = .ok (bytes r.val) ⦄ := by
  have hb := bool_items_bytes v.deref
  rw [show v.deref.val = v.val by simp [alloc.vec.Vec.deref]] at hb
  exact Vec.basic_root inst h hl _ _ rfl .bool rfl rfl 1 rfl (fun b : Bool => .bool b) boolByte
    (fun b => by cases b <;> rfl) v (serializeEach_bool v.val) hb

include hl in
/-- **`Vec<u8>`**: the `hash_tree_root` is EthLib's for `List[uint8, len]`, the list whose
limit is its own length (a `Vec` has no limit in its type). A field with a declared limit
needs `SszList`. -/
theorem VecU8.hash_tree_root.spec (v : alloc.vec.Vec Std.U8) :
    libssz_merkle.alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.U8.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.U8.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list Desc.uint8 v.length) (.seq (v.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  have hb : libssz_merkle.basic_items_bytes libssz_codec.U8.Insts.LibsszEncodeSszEncode v.deref
      ⦃ out => bytes out.val = concatParts (v.val.map fun x => uintBytes 1 x.val) ⦄ := by
    apply WP.spec_mono (basic_items_bytes_u8.spec v.deref)
    intro out hout
    rw [hout, concatParts_uintBytes_one]
    simp [alloc.vec.Vec.deref]
  exact Vec.basic_root inst h hl _ _ rfl (.uint 1) rfl rfl 1 rfl
    (fun x : Std.U8 => Value.uint x.val) (fun x : Std.U8 => uintBytes 1 x.val)
    (fun x => uintBytes_size 1 x.val) v
    (serializeEach_uintOf 1 (fun x : Std.U8 => x.val) (fun x => by scalar_tac) v.val) hb

include hl in
/-- **`Vec<u16>`**: the `hash_tree_root` is EthLib's for `List[uint16, len]`, the list whose
limit is its own length (a `Vec` has no limit in its type). A field with a declared limit
needs `SszList`. It requires that the `2 · length` bytes of the items fit in a `usize`, as they
do for any `Vec` in memory. -/
theorem VecU16.hash_tree_root.spec (v : alloc.vec.Vec Std.U16) (hsz : 2 * v.length ≤ Usize.max) :
    libssz_merkle.alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.U16.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.U16.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list Desc.uint16 v.length) (.seq (v.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  have hv := U16.fixed_slice_to_vec.spec v.deref (by simp [alloc.vec.Vec.deref]; omega)
  have hb := uint_items_bytes libssz_codec.U16.Insts.LibsszEncodeSszEncode rfl 2
    (fun x : Std.U16 => x.val) v.deref hv
  rw [show v.deref.val = v.val by simp [alloc.vec.Vec.deref]] at hb
  exact Vec.basic_root inst h hl _ _ rfl (.uint 2) rfl rfl 2 rfl
    (fun x : Std.U16 => Value.uint x.val) (fun x : Std.U16 => uintBytes 2 x.val)
    (fun x => uintBytes_size 2 x.val) v
    (serializeEach_uintOf 2 (fun x : Std.U16 => x.val) (fun x => by scalar_tac) v.val) hb

include hl in
/-- **`Vec<u32>`**: the `hash_tree_root` is EthLib's for `List[uint32, len]`, the list whose
limit is its own length (a `Vec` has no limit in its type). A field with a declared limit
needs `SszList`. It requires that the `4 · length` bytes of the items fit in a `usize`, as they
do for any `Vec` in memory. -/
theorem VecU32.hash_tree_root.spec (v : alloc.vec.Vec Std.U32) (hsz : 4 * v.length ≤ Usize.max) :
    libssz_merkle.alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.U32.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.U32.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list Desc.uint32 v.length) (.seq (v.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  have hv := U32.fixed_slice_to_vec.spec v.deref (by simp [alloc.vec.Vec.deref]; omega)
  have hb := uint_items_bytes libssz_codec.U32.Insts.LibsszEncodeSszEncode rfl 4
    (fun x : Std.U32 => x.val) v.deref hv
  rw [show v.deref.val = v.val by simp [alloc.vec.Vec.deref]] at hb
  exact Vec.basic_root inst h hl _ _ rfl (.uint 4) rfl rfl 4 rfl
    (fun x : Std.U32 => Value.uint x.val) (fun x : Std.U32 => uintBytes 4 x.val)
    (fun x => uintBytes_size 4 x.val) v
    (serializeEach_uintOf 4 (fun x : Std.U32 => x.val) (fun x => by scalar_tac) v.val) hb

include hl in
/-- **`Vec<u128>`**: the `hash_tree_root` is EthLib's for `List[uint128, len]`, the list whose
limit is its own length (a `Vec` has no limit in its type). A field with a declared limit
needs `SszList`. It requires that the `16 · length` bytes of the items fit in a `usize`, as they
do for any `Vec` in memory. -/
theorem VecU128.hash_tree_root.spec (v : alloc.vec.Vec Std.U128)
    (hsz : 16 * v.length ≤ Usize.max) :
    libssz_merkle.alloc.vec.Vec.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.U128.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.U128.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.list Desc.uint128 v.length) (.seq (v.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  have hv := U128.fixed_slice_to_vec.spec v.deref (by simp [alloc.vec.Vec.deref]; omega)
  have hb := uint_items_bytes libssz_codec.U128.Insts.LibsszEncodeSszEncode rfl 16
    (fun x : Std.U128 => x.val) v.deref hv
  rw [show v.deref.val = v.val by simp [alloc.vec.Vec.deref]] at hb
  exact Vec.basic_root inst h hl _ _ rfl (.uint 16) rfl rfl 16 rfl
    (fun x : Std.U128 => Value.uint x.val) (fun x : Std.U128 => uintBytes 16 x.val)
    (fun x => uintBytes_size 16 x.val) v
    (serializeEach_uintOf 16 (fun x : Std.U128 => x.val) (fun x => by scalar_tac) v.val) hb

end Roots

end Libssz.SszTypes
