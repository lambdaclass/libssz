module
public import Libssz.SszTypes.Proofs.Bits
public import Libssz.Proofs.Vectors
@[expose] public section

/-!
# Encode and decode of `SszList` and `SszVector`

Both types store their items in a `Vec<T>`, and their codec is a thin layer over the codec of
the crate `ssz`:

* `SszList<T, N>` decodes with `decode_list_with_max(bytes, N)`, so a list theorem of the item
  type at limit `N` is a theorem about `SszList`.
* `SszVector<T, N>` decodes with `decode_vector(bytes, N)`, whose theorems are in
  `Libssz/Proofs/Vectors.lean`.
* Both encode as `Vec<T>`. An `SszVector<T, N>` holds `N` items, and a sequence of `N` items
  encodes the same as a vector and as a list (`serialize_vector_eq_list`). The encode theorems
  cover the items `u8`, `u64` and `[u8; M]`.

The two generic theorems come first, then the item types of the consensus containers: `u8`,
`u64`, `[u8; M]`, and lists of lists of bytes (`transactions` of `ExecutionPayload`).
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Ssz
open Libssz.Proofs
open libssz_codec (decode.SszDecode encode.SszEncode)

namespace Libssz.SszTypes

/-! ## Decode -/

/-- **Decode of `SszList<T, N>`**, from the list theorem of the item type at limit `N`. -/
theorem SszList.from_ssz_bytes.spec {T : Type} (N : Std.Usize) (inst : decode.SszDecode T)
    (d : Desc) (toV : T → Value)
    (hlist : ∀ s : Slice Std.U8, s.length < 2 ^ 32 →
      libssz_codec.decode.decode_list_with_max inst s N ⦃ r =>
        Agrees (fun v : alloc.vec.Vec T => .seq (v.val.map toV)) r
          (deserialize (.list d N.val) (bytes s.val)) ⦄)
    (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N inst s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList T N => .seq (l.val.map toV)) r
        (deserialize (.list d N.val) (bytes s.val)) ⦄ := by
  unfold libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  have h := hlist s hs
  apply WP.spec_bind h
  intro r hr
  cases r with
  | Ok v =>
    simp only [core.result.Result.map_Ok, libssz_types.P.Insts.CoreOpsFunctionFnOnceTupleVecSszList,
      libssz_types.P.Insts.CoreOpsFunctionFnOnceTupleVecSszList.call_once,
      libssz_types.list.SszList.constructor, bind_tc_ok]
    rw [WP.spec_ok]
    exact hr
  | Err e =>
    simp only [core.result.Result.map_Err]
    rw [WP.spec_ok]
    exact hr

/-- **Decode of `SszVector<T, N>`**, from the vector theorem of the item type at `N`. -/
theorem SszVector.from_ssz_bytes.spec {T : Type} (N : Std.Usize) (inst : decode.SszDecode T)
    (d : Desc) (toV : T → Value)
    (hvec : ∀ s : Slice Std.U8, s.length < 2 ^ 32 →
      libssz_codec.decode.decode_vector inst s N ⦃ r =>
        Agrees (fun v : alloc.vec.Vec T => .seq (v.val.map toV)) r
          (deserialize (.vector d N.val) (bytes s.val)) ⦄)
    (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N inst s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector T N => .seq (v.val.map toV)) r
        (deserialize (.vector d N.val) (bytes s.val)) ⦄ := by
  unfold libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  have h := hvec s hs
  apply WP.spec_bind h
  intro r hr
  cases r with
  | Ok v =>
    simp only [core.result.Result.map_Ok,
      libssz_types.P.Insts.CoreOpsFunctionFnOnceTupleVecSszVector,
      libssz_types.P.Insts.CoreOpsFunctionFnOnceTupleVecSszVector.call_once,
      libssz_types.vector.SszVector.constructor, bind_tc_ok]
    rw [WP.spec_ok]
    exact hr
  | Err e =>
    simp only [core.result.Result.map_Err]
    rw [WP.spec_ok]
    exact hr

/-- `SszList<u8, N>::from_ssz_bytes`. -/
theorem SszListU8.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.U8.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList Std.U8 N => .seq (l.val.map fun x => .uint x.val))
        r (deserialize (.list Desc.uint8 N.val) (bytes s.val)) ⦄ := by
  exact SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => U8.decode_list.spec s N hs) s hs

/-- `SszList<u64, N>::from_ssz_bytes`. -/
theorem SszListU64.from_ssz_bytes.spec (N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.U64.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList Std.U64 N => .seq (l.val.map fun x => .uint x.val))
        r (deserialize (.list Desc.uint64 N.val) (bytes s.val)) ⦄ := by
  exact SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => U64.decode_list.spec s N hs) s hs

/-- `SszList<[u8; M], N>::from_ssz_bytes`, for `0 < M`. -/
theorem SszListU8M.from_ssz_bytes.spec (M N : Std.Usize) (hM : 0 < M.val) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode M) s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList (Array Std.U8 M) N =>
          .seq (l.val.map fun a => .bytes (bytes a.val)))
        r (deserialize (.list (.byteVector M.val) N.val) (bytes s.val)) ⦄ := by
  exact SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => ArrayU8N.decode_list.spec M s N hM hs) s hs

/-- `SszList<SszList<u8, M>, N>::from_ssz_bytes`: the list theorem composes. -/
theorem SszListSszListU8.from_ssz_bytes.spec (M N : Std.Usize) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.list.SszList.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      (libssz_types.list.SszList.Insts.LibsszDecodeSszDecode M
        libssz_codec.U8.Insts.LibsszDecodeSszDecode) s ⦃ r =>
      Agrees (fun l : libssz_types.list.SszList (libssz_types.list.SszList Std.U8 M) N =>
          .seq (l.val.map fun t => .seq (t.val.map fun x => .uint x.val)))
        r (deserialize (.list (.list Desc.uint8 M.val) N.val) (bytes s.val)) ⦄ := by
  refine SszList.from_ssz_bytes.spec N _ _ _ (fun s hs => ?_) s hs
  exact decode_var_list.spec _ (.list Desc.uint8 M.val) _ rfl rfl
    (fun s hs => SszListU8.from_ssz_bytes.spec M s hs) s N hs

/-- `SszVector<u8, N>::from_ssz_bytes`, for `0 < N` (SSZ has no empty vector). -/
theorem SszVectorU8.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val) (s : Slice Std.U8)
    (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.U8.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector Std.U8 N =>
          .seq (v.val.map fun x => .uint x.val))
        r (deserialize (.vector Desc.uint8 N.val) (bytes s.val)) ⦄ := by
  refine SszVector.from_ssz_bytes.spec N _ _ _ (fun s hs => ?_) s hs
  exact decode_fixed_vector.spec _ Desc.uint8 _ 1#usize rfl (by decide) rfl rfl
    (fun s max hs => U8.decode_list.spec s max hs) s N hN (by scalar_tac) hs

/-- `SszVector<u64, N>::from_ssz_bytes`, for `0 < N` and `8 · N` within `usize`. -/
theorem SszVectorU64.from_ssz_bytes.spec (N : Std.Usize) (hN : 0 < N.val)
    (hN8 : 8 * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      libssz_codec.U64.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector Std.U64 N =>
          .seq (v.val.map fun x => .uint x.val))
        r (deserialize (.vector Desc.uint64 N.val) (bytes s.val)) ⦄ := by
  refine SszVector.from_ssz_bytes.spec N _ _ _ (fun s hs => ?_) s hs
  exact decode_fixed_vector.spec _ Desc.uint64 _ 8#usize rfl (by decide) rfl rfl
    (fun s max hs => U64.decode_list.spec s max hs) s N hN (by simpa using hN8) hs

/-- `SszVector<[u8; M], N>::from_ssz_bytes`, for `0 < M`, `0 < N` and `M · N` within `usize`. -/
theorem SszVectorU8M.from_ssz_bytes.spec (M N : Std.Usize) (hM : 0 < M.val) (hN : 0 < N.val)
    (hMN : M.val * N.val ≤ Usize.max) (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.vector.SszVector.Insts.LibsszDecodeSszDecode.from_ssz_bytes N
      (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode M) s ⦃ r =>
      Agrees (fun v : libssz_types.vector.SszVector (Array Std.U8 M) N =>
          .seq (v.val.map fun a => .bytes (bytes a.val)))
        r (deserialize (.vector (.byteVector M.val) N.val) (bytes s.val)) ⦄ := by
  refine SszVector.from_ssz_bytes.spec N _ _ _ (fun s hs => ?_) s hs
  exact decode_fixed_vector.spec _ (.byteVector M.val) _ M rfl hM rfl rfl
    (fun s max hs => ArrayU8N.decode_list.spec M s max hM hs) s N hN hMN hs

/-! ## Encode -/

/-- `SszList<u64, N>::ssz_append` appends the EthLib encoding of a list within its limit. -/
theorem SszListU64.ssz_append.spec {N : Std.Usize} (l : libssz_types.list.SszList Std.U64 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : 8 * l.length < 2 ^ 32)
    (hb : buf.length + 8 * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U64.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list Desc.uint64 N.val) (.seq (l.val.map fun x => .uint x.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
  exact U64.encode_list.spec l buf N.val hl hsz hb

/-- `SszList<u8, N>::ssz_append` appends the EthLib encoding of a list within its limit. -/
theorem SszListU8.ssz_append.spec {N : Std.Usize} (l : libssz_types.list.SszList Std.U8 N)
    (buf : alloc.vec.Vec Std.U8) (hl : l.length ≤ N.val) (hsz : l.length < 2 ^ 32)
    (hb : buf.length + l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U8.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.list Desc.uint8 N.val) (.seq (l.val.map fun x => .uint x.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
  exact U8.encode_list.spec l buf N.val hl (by simpa using hsz) (by simpa using hb)

/-- `SszList<[u8; M], N>::ssz_append` appends the EthLib encoding of a list within its limit. -/
theorem SszListU8M.ssz_append.spec {M N : Std.Usize}
    (l : libssz_types.list.SszList (Array Std.U8 M) N) (buf : alloc.vec.Vec Std.U8)
    (hl : l.length ≤ N.val) (hM32 : M.val < 2 ^ 32) (hsz : M.val * l.length < 2 ^ 32)
    (hb : buf.length + M.val * l.length ≤ Usize.max) :
    libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
      (libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode M) l buf ⦃ buf' =>
      ∃ enc, serialize (.list (.byteVector M.val) N.val)
          (.seq (l.val.map fun a => .bytes (bytes a.val))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.list.SszList.Insts.LibsszEncodeSszEncode.ssz_append
  exact ArrayU8N.encode_list.spec M l buf N.val hl hM32 hsz hb

/-- `SszVector<u8, N>::ssz_append` appends the EthLib encoding of a vector that holds its `N`
items. -/
theorem SszVectorU8.ssz_append.spec {N : Std.Usize} (v : libssz_types.vector.SszVector Std.U8 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : v.length < 2 ^ 32)
    (hb : buf.length + v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U8.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector Desc.uint8 N.val) (.seq (v.val.map fun x => .uint x.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
  have h := U8.encode_list.spec v buf N.val hl.le (by simpa using hsz) (by simpa using hb)
  refine WP.spec_mono h ?_
  rintro buf' ⟨enc, he, hb'⟩
  refine ⟨enc, ?_, hb'⟩
  rw [serialize_vector_eq_list _ _ _ (by simpa using hl)]
  exact he

/-- `SszVector<u64, N>::ssz_append` appends the EthLib encoding of a vector that holds its `N`
items. -/
theorem SszVectorU64.ssz_append.spec {N : Std.Usize} (v : libssz_types.vector.SszVector Std.U64 N)
    (buf : alloc.vec.Vec Std.U8) (hl : v.length = N.val) (hsz : 8 * v.length < 2 ^ 32)
    (hb : buf.length + 8 * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U64.Insts.LibsszEncodeSszEncode v buf ⦃ buf' =>
      ∃ enc, serialize (.vector Desc.uint64 N.val) (.seq (v.val.map fun x => .uint x.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
  have h := U64.encode_list.spec v buf N.val hl.le hsz hb
  refine WP.spec_mono h ?_
  rintro buf' ⟨enc, he, hb'⟩
  refine ⟨enc, ?_, hb'⟩
  rw [serialize_vector_eq_list _ _ _ (by simpa using hl)]
  exact he

/-- `SszVector<[u8; M], N>::ssz_append` appends the EthLib encoding of a vector that holds its
`N` items. -/
theorem SszVectorU8M.ssz_append.spec {M N : Std.Usize}
    (v : libssz_types.vector.SszVector (Array Std.U8 M) N) (buf : alloc.vec.Vec Std.U8)
    (hl : v.length = N.val) (hM32 : M.val < 2 ^ 32) (hsz : M.val * v.length < 2 ^ 32)
    (hb : buf.length + M.val * v.length ≤ Usize.max) :
    libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
      (libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode M) v buf ⦃ buf' =>
      ∃ enc, serialize (.vector (.byteVector M.val) N.val)
          (.seq (v.val.map fun a => .bytes (bytes a.val))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.vector.SszVector.Insts.LibsszEncodeSszEncode.ssz_append
  have h := ArrayU8N.encode_list.spec M v buf N.val hl.le hM32 hsz hb
  refine WP.spec_mono h ?_
  rintro buf' ⟨enc, he, hb'⟩
  refine ⟨enc, ?_, hb'⟩
  rw [serialize_vector_eq_list _ _ _ (by simpa using hl)]
  exact he

end Libssz.SszTypes
