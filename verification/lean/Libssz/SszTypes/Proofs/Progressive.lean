module
public import Libssz.SszTypes.Proofs.Codec
public import Libssz.SszTypes.Proofs.Roots
@[expose] public section

/-!
# `ProgressiveList`

`ProgressiveList<T>` (EIP-7916) stores its items in a `Vec<T>` and has no limit. It encodes and
decodes as `Vec<T>`; its root is the progressive tree of the items, with the length mixed in.

Its EthLib type is `ProgressiveList[elem]` without a limit (`.progressiveList elem none`):

* without a limit, it serializes as a list whose limit is its own length;
* it deserializes as a list of limit `usize::MAX`: both refuse an input of `2^32` bytes or
  more, and a shorter one cannot hold more items than that.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Ssz
open Libssz.Proofs
open Libssz.Merkle
open libssz_codec (decode.SszDecode encode.SszEncode)

namespace Libssz.SszTypes

/-! ## EthLib: a progressive list as a list -/

/-- A progressive list without a limit serializes as a list whose limit is its length. -/
theorem serialize_progressiveList_eq_list (elem : Desc) (values : List Value) :
    serialize (.progressiveList elem none) (.seq values) =
      serialize (.list elem values.length) (.seq values) := by
  simp [serialize, boundCheck]

/-- `usize::MAX` is at least `2^32 - 1`. -/
theorem usize_max_ge : 2 ^ 32 - 1 ≤ core.num.Usize.MAX.val := by
  have : core.num.Usize.MAX.val = Usize.max := rfl
  rw [this]
  cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits]

/-- The slices of a list without a limit are those with a limit of at least `2^32 - 1`. -/
private theorem listSlices_none_eq (elem : Desc) (data : Bytes) (cap : Nat) (hcap : 2 ^ 32 - 1 ≤ cap) :
    listSlices elem none data = listSlices elem (some cap) data := by
  unfold listSlices
  by_cases h1 : data.size ≥ 2 ^ (8 * bytesPerOffset)
  · simp [h1, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  have h1' : data.size < 2 ^ 32 := Nat.lt_of_not_le h1
  by_cases h2 : data.size = 0
  · simp [h2]
  cases hf : elem.fixedSize with
  | some width =>
    by_cases h3 : width = 0
    · simp [h1, h2, h3, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    by_cases h4 : data.size % width = 0
    · have : ¬ (data.size / width > cap) := by have := Nat.div_le_self data.size width; omega
      simp [h1, h2, h3, h4, this]
    · simp [h1, h2, h3, h4, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  | none =>
    simp only [h1, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    by_cases h5 : data.size < readUint data 0 bytesPerOffset
    · simp [h5]
    · have : ¬ cap < readUint data 0 bytesPerOffset / bytesPerOffset := by
        have := Nat.div_le_self (readUint data 0 bytesPerOffset) bytesPerOffset; omega
      simp [h5, this]

/-- A progressive list without a limit deserializes as a list of limit `usize::MAX`: both
refuse an input of `2^32` bytes or more, and a shorter one holds no more items than that. -/
theorem deserialize_progressiveList_eq_list (elem : Desc) (data : Bytes) :
    deserialize (.progressiveList elem none) data =
      deserialize (.list elem core.num.Usize.MAX.val) data := by
  rw [deserialize, deserialize, listSlices_none_eq elem data _ usize_max_ge]

/-- A limit bounds the count, not the encoding: up to it, a progressive list with a limit
serializes as one without. -/
theorem serialize_progressiveList_limit (elem : Desc) (limit : Nat) (values : List Value)
    (h : values.length ≤ limit) :
    serialize (.progressiveList elem (some limit)) (.seq values) =
      serialize (.progressiveList elem none) (.seq values) := by
  simp [serialize, boundCheck, h]

/-- A progressive list with a limit deserializes as a list of the same limit. -/
theorem deserialize_progressiveList_limit (elem : Desc) (limit : Nat) (data : Bytes) :
    deserialize (.progressiveList elem (some limit)) data =
      deserialize (.list elem limit) data := by
  rw [deserialize, deserialize]

/-- A limit bounds the count, not the tree: up to it, a progressive list with a limit has the
root of one without. -/
theorem hashTreeRoot_progressiveList_limit (elem : Desc) (limit : Nat) (values : List Value)
    (h : values.length ≤ limit) :
    hashTreeRoot (.progressiveList elem (some limit)) (.seq values) =
      hashTreeRoot (.progressiveList elem none) (.seq values) := by
  have hlay : merkleLayout (.progressiveList elem (some limit)) (.seq values) =
      merkleLayout (.progressiveList elem none) (.seq values) := by
    simp [merkleLayout, boundCheck, h]
  rw [hashTreeRoot_eq_nesting, hashTreeRoot_eq_nesting,
    show (Desc.progressiveList elem (some limit)).nesting = elem.nesting + 1 from rfl,
    show (Desc.progressiveList elem none).nesting = elem.nesting + 1 from rfl,
    hashTreeRootAt_succ, hashTreeRootAt_succ, hlay]

/-- **The root of a progressive list of basic items** according to EthLib: the progressive tree
of the packed items, and the length mixed in on the right. -/
theorem hashTreeRoot_progressiveList_basic (elem : Desc) (hb : elem.isBasic = true)
    (hn : elem.nesting = 1) (values : List Value) (parts : List Bytes)
    (hser : serializeEach elem values = .ok parts) :
    hashTreeRoot (.progressiveList elem none) (.seq values) =
      (lengthWord values.length).map
        fun word => mixIn (merkleizeProgressiveUnchecked (packElements parts).toList) word := by
  rw [hashTreeRoot_eq_nesting, show (Desc.progressiveList elem none).nesting = 1 + 1 by
    simp [Desc.nesting, hn], hashTreeRootAt_succ]
  cases hword : lengthWord values.length with
  | error e =>
    simp [merkleLayout, boundCheck, hword, Except.map, Pure.pure, Except.pure, Bind.bind,
      Except.bind]
  | ok word =>
  have hlay : merkleLayout (.progressiveList elem none) (.seq values) =
      .ok (MerkleLayout.packing (packElements parts) none (some word)) := by
    simp [merkleLayout, sequenceLayout, hb, hser, hword, boundCheck, Pure.pure, Except.pure,
      Bind.bind, Except.bind]
  simp only [hlay, Bind.bind, Except.bind]
  simp only [layoutChunksAt_eq, MerkleLayout.packing, Leaves.count, Option.getD_none,
    Array.extract_size]
  simp [Pure.pure, Except.pure, Except.map]

/-- **The root of a progressive list of composite items** according to EthLib: the progressive
tree of the item roots, and the length mixed in on the right. -/
theorem hashTreeRoot_progressiveList_composite (elem : Desc) (hb : elem.isBasic = false)
    (values : List Value) (roots : List Bytes)
    (hroots : values.mapM (hashTreeRoot elem) = .ok roots) :
    hashTreeRoot (.progressiveList elem none) (.seq values) =
      (lengthWord values.length).map
        fun word => mixIn (merkleizeProgressiveUnchecked roots) word := by
  rw [hashTreeRoot_eq_nesting,
    show (Desc.progressiveList elem none).nesting = elem.nesting + 1 from rfl, hashTreeRootAt_succ]
  cases hword : lengthWord values.length with
  | error e =>
    simp [merkleLayout, boundCheck, hword, Except.map, Pure.pure, Except.pure, Bind.bind,
      Except.bind]
  | ok word =>
  have hlay : merkleLayout (.progressiveList elem none) (.seq values) =
      .ok (MerkleLayout.nesting (values.map fun v => some (elem, v)) none (some word)) := by
    simp [merkleLayout, sequenceLayout, hb, hword, boundCheck, Pure.pure, Except.pure,
      Bind.bind, Except.bind]
  have hchunks : layoutChunksAt elem.nesting
      (MerkleLayout.nesting (values.map fun v => some (elem, v)) none (some word)) =
        .ok roots.toArray := by
    simp only [layoutChunksAt_eq, MerkleLayout.nesting, Leaves.count, Option.getD_none,
      List.drop_zero, Nat.sub_zero, List.take_length]
    rw [List.mapM_map]
    rw [mapM_congr _ (hashTreeRoot elem) _ (by
      intro v _
      show hashTreeRootAt _ elem v = hashTreeRoot elem v
      exact hashTreeRootAt_eq_hashTreeRoot _ _ _ (Nat.le_refl _)), hroots]
    rfl
  simp only [hlay, Bind.bind, Except.bind]
  rw [hchunks]
  simp only [MerkleLayout.nesting]
  simp [Pure.pure, Except.pure, Except.map]

/-! ## Decode -/

/-- **Decode of `ProgressiveList<T>`**, from the theorem of `Vec<T>`, on fewer than `2^32`
bytes. -/
theorem ProgressiveList.from_ssz_bytes.spec {T : Type} (inst : decode.SszDecode T)
    (d : Desc) (toV : T → Value)
    (hvec : ∀ s : Slice Std.U8, s.length < 2 ^ 32 →
      libssz_codec.alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes inst s ⦃ r =>
        Agrees (fun v : alloc.vec.Vec T => .seq (v.val.map toV)) r
          (deserialize (.list d core.num.Usize.MAX.val) (bytes s.val)) ⦄)
    (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      inst s ⦃ r =>
      Agrees (fun l : libssz_types.progressive_list.ProgressiveList T => .seq (l.val.map toV)) r
        (deserialize (.progressiveList d none) (bytes s.val)) ⦄ := by
  unfold libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  rw [deserialize_progressiveList_eq_list d _]
  apply WP.spec_bind (hvec s hs)
  intro r hr
  cases r with
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [WP.spec_ok]
    exact hr
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    rw [WP.spec_ok]
    exact hr

/-- `ProgressiveList<u8>::from_ssz_bytes`. -/
theorem ProgressiveListU8.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.U8.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.progressive_list.ProgressiveList Std.U8 =>
          .seq (l.val.map fun x => .uint x.val))
        r (deserialize (.progressiveList Desc.uint8 none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _ (fun s hs => U8.vec_from_ssz_bytes.spec s hs) s hs

/-- `ProgressiveList<u64>::from_ssz_bytes`. -/
theorem ProgressiveListU64.from_ssz_bytes.spec (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.U64.Insts.LibsszDecodeSszDecode s ⦃ r =>
      Agrees (fun l : libssz_types.progressive_list.ProgressiveList Std.U64 =>
          .seq (l.val.map fun x => .uint x.val))
        r (deserialize (.progressiveList Desc.uint64 none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _ (fun s hs => U64.vec_from_ssz_bytes.spec s hs) s hs

/-- `ProgressiveList<[u8; M]>::from_ssz_bytes`, for `0 < M`. -/
theorem ProgressiveListU8M.from_ssz_bytes.spec (M : Std.Usize) (hM : 0 < M.val)
    (s : Slice Std.U8) (hs : s.length < 2 ^ 32) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      (libssz_codec.ArrayU8N.Insts.LibsszDecodeSszDecode M) s ⦃ r =>
      Agrees (fun l : libssz_types.progressive_list.ProgressiveList (Array Std.U8 M) =>
          .seq (l.val.map fun a => .bytes (bytes a.val)))
        r (deserialize (.progressiveList (.byteVector M.val) none) (bytes s.val)) ⦄ :=
  ProgressiveList.from_ssz_bytes.spec _ _ _
    (fun s hs => ArrayU8N.vec_from_ssz_bytes.spec M s hM hs) s hs

/-- **Divergence on inputs of 4 GiB or more**: `ProgressiveList<u64>` accepts one whose size is
a multiple of 8, and EthLib refuses it (`offsetOverflow`), as for a list. -/
theorem ProgressiveListU64.decode_diverges (s : Slice Std.U8) (hs : 2 ^ 32 ≤ s.length)
    (hm : s.length % 8 = 0) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
      libssz_codec.U64.Insts.LibsszDecodeSszDecode s ⦃ r =>
      (∃ v, r = .Ok v) ∧
      deserialize (.progressiveList Desc.uint64 none) (bytes s.val) =
        .error (.offsetOverflow s.length) ⦄ := by
  unfold libssz_types.progressive_list.ProgressiveList.Insts.LibsszDecodeSszDecode.from_ssz_bytes
  simp only [libssz_types.alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes,
    libssz_codec.alloc.vec.Vec.Insts.LibsszDecodeSszDecode.from_ssz_bytes]
  rw [deserialize_progressiveList_eq_list]
  apply WP.spec_bind (U64.decode_list_diverges s core.num.Usize.MAX hs hm (by
    have h1 : s.length ≤ Usize.max := s.length_ineq
    have h2 : core.num.Usize.MAX.val = Usize.max := rfl
    have h3 : s.length / 8 ≤ s.length := Nat.div_le_self _ _
    omega))
  rintro r ⟨⟨v, rfl⟩, hd⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [WP.spec_ok]
  exact ⟨⟨_, rfl⟩, hd⟩

/-! ## Encode -/

/-- `ProgressiveList<u64>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListU64.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList Std.U64) (buf : alloc.vec.Vec Std.U8)
    (hsz : 8 * l.length < 2 ^ 32) (hb : buf.length + 8 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U64.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList Desc.uint64 none)
          (.seq (l.val.map fun x => .uint x.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
  refine WP.spec_mono (U64.encode_list.spec l buf l.length le_rfl hsz hb) ?_
  rintro buf' ⟨enc, he, hb'⟩
  refine ⟨enc, ?_, hb'⟩
  rw [serialize_progressiveList_eq_list, List.length_map]
  exact he

/-- `ProgressiveList<u8>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListU8.ssz_append.spec
    (l : libssz_types.progressive_list.ProgressiveList Std.U8) (buf : alloc.vec.Vec Std.U8)
    (hsz : l.length < 2 ^ 32) (hb : buf.length + l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      libssz_codec.U8.Insts.LibsszEncodeSszEncode l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList Desc.uint8 none)
          (.seq (l.val.map fun x => .uint x.val)) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
  refine WP.spec_mono (U8.encode_list.spec l buf l.length le_rfl (by simpa using hsz) (by simpa using hb)) ?_
  rintro buf' ⟨enc, he, hb'⟩
  refine ⟨enc, ?_, hb'⟩
  rw [serialize_progressiveList_eq_list, List.length_map]
  exact he

/-- `ProgressiveList<[u8; M]>::ssz_append` appends the EthLib encoding. -/
theorem ProgressiveListU8M.ssz_append.spec {M : Std.Usize}
    (l : libssz_types.progressive_list.ProgressiveList (Array Std.U8 M))
    (buf : alloc.vec.Vec Std.U8) (hM32 : M.val < 2 ^ 32) (hsz : M.val * l.length < 2 ^ 32)
    (hb : buf.length + M.val * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
      (libssz_codec.ArrayU8N.Insts.LibsszEncodeSszEncode M) l buf ⦃ buf' =>
      ∃ enc, serialize (.progressiveList (.byteVector M.val) none)
          (.seq (l.val.map fun a => .bytes (bytes a.val))) = .ok enc ∧
        bytes buf'.val = bytes buf.val ++ enc ⦄ := by
  unfold libssz_types.progressive_list.ProgressiveList.Insts.LibsszEncodeSszEncode.ssz_append
  refine WP.spec_mono (ArrayU8N.encode_list.spec M l buf l.length le_rfl hM32 hsz hb) ?_
  rintro buf' ⟨enc, he, hb'⟩
  refine ⟨enc, ?_, hb'⟩
  rw [serialize_progressiveList_eq_list, List.length_map]
  exact he

/-! ## Root -/

section Roots

variable {H : Type} (inst : libssz_merkle.Sha256Hasher H) (h : H) (hl : Lawful inst h)

include hl in
/-- **The `hash_tree_root` of `ProgressiveList<T>` for composite items**: if `T` says it is not
basic, and its rows give the EthLib root for the (non-basic) descriptor `elem` on the items that
satisfy `good`, the list's root is the EthLib root for `ProgressiveList[elem]`. It requires that
each item satisfies its invariant, and that `12` times the length fits in a `usize`, the bound
under which the progressive merkleization cannot overflow. -/
theorem ProgressiveList.composite_root {T : Type} (HI : libssz_merkle.HashTreeRoot T)
    (EI : libssz_codec.encode.SszEncode T)
    (hbasic : HI.is_basic_type = ok false) (elem : Desc) (helem : elem.isBasic = false)
    (val : T → Value) (good : T → Prop) (d : Nat) (hrows : Rows inst h HI elem val good d)
    (l : libssz_types.progressive_list.ProgressiveList T)
    (hgood : ∀ x ∈ l.val, good x) (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      HI EI inst l h ⦃ r =>
      hashTreeRoot (.progressiveList elem none) (.seq (l.val.map val)) = .ok (bytes r.val) ⦄ := by
  unfold
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
  simp only [libssz_types.progressive_list.ProgressiveList.len, bind_ok, hbasic,
    Bool.false_eq_true, ↓reduceIte, lift, alloc.vec.Vec.deref_mut,
    libssz_types.libssz_merkle.merkleize_progressive, libssz_types.libssz_merkle.mix_in_length,
    libssz_types.libssz_merkle.hash_tree_roots]
  step with alloc.vec.from_elem_global_spec _ _ _ (clone_node _) as ⟨ roots, hrv, hrl ⟩
  have hd : (alloc.vec.Vec.deref l).val = l.val := by simp [alloc.vec.Vec.deref]
  have hrl' : roots.slice.length = l.slice.length := by
    have e2 : roots.slice.length = roots.length := rfl
    rw [e2, hrl]
    simp
    rfl
  step with hash_tree_roots.spec inst h hl HI elem val good d hrows (alloc.vec.Vec.deref l)
    (by rw [hd]; exact hgood) roots.slice (by
      have : (alloc.vec.Vec.deref l).length = l.slice.length := by
        simp [alloc.vec.Vec.deref, Slice.length]
        rfl
      omega)
    as ⟨ s2, hs2len, hs2, _ ⟩
  have hF := roots_forall₂ elem val l roots s2 hrl' hs2len hs2
  set chunks : alloc.vec.Vec Node := { slice := s2 } with hchunks
  have hroots := mapM_of_forall₂ elem val l.val chunks.val hF
  have hlen' : chunks.val.length = l.val.length := hF.length_eq.symm
  step with merkleize_progressive.spec inst h hl (alloc.vec.Vec.deref chunks) (by
      have e1 : (alloc.vec.Vec.deref chunks).length = chunks.val.length := by
        simp [alloc.vec.Vec.deref]
      have e2 : alloc.vec.Vec.length l = l.val.length := rfl
      omega)
    as ⟨ root, hroot ⟩
  step with mix_in_length.spec inst h hl root (alloc.vec.Vec.len l) as ⟨ r, word, hword, hr ⟩
  rw [hashTreeRoot_progressiveList_composite elem helem _ _ hroots, hr, hroot]
  have hword' : lengthWord l.val.length = .ok word := by simpa using hword
  have e3 : (chunksOf (alloc.vec.Vec.deref chunks).val).toList =
      chunks.val.map fun r => bytes r.val := by simp [chunksOf, alloc.vec.Vec.deref]
  rw [e3, List.length_map, hword']
  rfl

include hl in
/-- The basic-item path of `ProgressiveList<T>`: the bytes `C` of the items, packed into nodes,
merkleized progressively, with the length mixed in on the right. -/
theorem ProgressiveList.basic_rust {T : Type} (HI : libssz_merkle.HashTreeRoot T)
    (EI : libssz_codec.encode.SszEncode T) (hbasic : HI.is_basic_type = ok true)
    (l : libssz_types.progressive_list.ProgressiveList T) (C : Bytes)
    (hbytes : libssz_types.hash_tree_root.basic_items_bytes EI (alloc.vec.Vec.deref l)
      ⦃ out => bytes out.val = C ⦄)
    (hcap : 12 * chunksForBytes C.size ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      HI EI inst l h ⦃ r =>
      ((lengthWord l.val.length).map
        fun word => mixIn (merkleizeProgressiveUnchecked (packBytes C).toList) word) =
        .ok (bytes r.val) ⦄ := by
  unfold
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
  simp only [libssz_types.progressive_list.ProgressiveList.len, bind_ok, hbasic, ↓reduceIte,
    Std.bind_assoc]
  apply WP.spec_bind hbytes
  intro b hb
  simp only [libssz_types.libssz_merkle.pack, libssz_types.libssz_merkle.merkleize_progressive,
    libssz_types.libssz_merkle.mix_in_length]
  apply WP.spec_bind (pack.spec b.deref)
  intro chunks hc
  have hc' : chunksOf chunks.val = packBytes C := by
    rw [hc]; congr 1; simpa [alloc.vec.Vec.deref] using hb
  have hd : (alloc.vec.Vec.deref chunks).val = chunks.val := by simp [alloc.vec.Vec.deref]
  step with merkleize_progressive.spec inst h hl (alloc.vec.Vec.deref chunks) (by
      have e1 : (alloc.vec.Vec.deref chunks).length = chunks.val.length := by
        simp [alloc.vec.Vec.deref]
      have e2 : chunks.val.length = chunksForBytes C.size := by
        rw [← chunksOf_size, hc', packBytes_size]; rfl
      omega)
    as ⟨ root, hroot ⟩
  step with mix_in_length.spec inst h hl root (alloc.vec.Vec.len l) as ⟨ r, word, hword, hr ⟩
  rw [hd, hc'] at hroot
  have hword' : lengthWord l.val.length = .ok word := by simpa using hword
  rw [hr, hroot, hword']
  rfl

include hl in
/-- **`ProgressiveList<u64>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[uint64]`. It requires that `8` times the length fits in a `usize`: the Rust code
lays the items out as bytes. -/
theorem ProgressiveListU64.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList Std.U64)
    (hsz : 8 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.U64.Insts.Libssz_merkleHashTreeRoot
      libssz_types.U64.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList Desc.uint64 none) (.seq (l.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  set C := concatParts (l.val.map fun x => uintBytes 8 x.val) with hC
  have hCs : C.size = 8 * l.length := by rw [hC, concatParts_uint_size]
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := usize_max_ge
  apply WP.spec_mono (ProgressiveList.basic_rust inst h hl _ _ rfl l C ?_ ?_)
  · intro r hr
    rw [hashTreeRoot_progressiveList_basic Desc.uint64 rfl rfl _ _ (serializeEach_u64 l.val),
      packElements_concat, ← hC, List.length_map, hr]
  · rw [basic_items_bytes_eq _ rfl]
    have : alloc.vec.Vec.length l = (l.val).length := rfl
    apply WP.spec_mono (basic_items_bytes_u64.spec (alloc.vec.Vec.deref l)
      (by simp [alloc.vec.Vec.deref]; omega))
    intro out hout
    rw [hout, hC]
    simp [alloc.vec.Vec.deref]
  · rw [hCs]
    simp only [chunksForBytes, bytesPerChunk]
    omega

include hl in
/-- **`ProgressiveList<[u8; M]>`**: EthLib's for `ProgressiveList[ByteVector[M]]`, one node per
array. It requires that `12` times the length fits in a `usize`. -/
theorem ProgressiveListU8N.hash_tree_root.spec {M : Std.Usize}
    (l : libssz_types.progressive_list.ProgressiveList (Std.Array Std.U8 M))
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      (libssz_types.ArrayU8N.Insts.Libssz_merkleHashTreeRoot M)
      (libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode M) inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.byteVector M.val) none)
        (.seq (l.val.map fun a => .bytes (bytes a.val))) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl _ _ u8n_not_basic (.byteVector M.val) rfl _ _ 0
    (ArrayU8N.rows inst h hl) l (fun _ _ => trivial) hcap

include hl in
/-- The basic path of `ProgressiveList<T>` for items that are `w`-byte integers `f x`. -/
private theorem ProgressiveList.basic_uint {T : Type} (HI : libssz_merkle.HashTreeRoot T)
    (EI : libssz_codec.encode.SszEncode T) (hbasic : HI.is_basic_type = ok true)
    (w : Nat) (f : T → Nat) (hf : ∀ x, f x < 2 ^ (8 * w))
    (l : libssz_types.progressive_list.ProgressiveList T)
    (hbytes : libssz_types.hash_tree_root.basic_items_bytes EI (alloc.vec.Vec.deref l)
      ⦃ out => bytes out.val = concatParts (l.val.map fun x => uintBytes w (f x)) ⦄)
    (hsz : w * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      HI EI inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.uint w) none) (.seq (l.val.map fun x => .uint (f x))) =
        .ok (bytes r.val) ⦄ := by
  set C := concatParts (l.val.map fun x => uintBytes w (f x)) with hC
  have hCs : C.size = w * l.length := by rw [hC, concatParts_uint_size]
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := usize_max_ge
  have hser : serializeEach (.uint w) ((l.val.map f).map .uint) =
      .ok ((l.val.map f).map (uintBytes w)) :=
    serializeEach_uint w _ (by
      intro n hn
      obtain ⟨ x, _, rfl ⟩ := List.mem_map.mp hn
      exact hf x)
  rw [List.map_map, List.map_map] at hser
  apply WP.spec_mono (ProgressiveList.basic_rust inst h hl _ _ hbasic l C hbytes ?_)
  · intro r hr
    rw [hashTreeRoot_progressiveList_basic (.uint w) rfl rfl _ _ (by exact hser),
      packElements_concat]
    have e : (uintBytes w ∘ f) = fun x => uintBytes w (f x) := rfl
    rw [e, ← hC, List.length_map, hr]
  · rw [hCs]
    generalize w * l.length = n at hsz ⊢
    simp only [chunksForBytes, bytesPerChunk]
    omega

include hl in
/-- **`ProgressiveList<u8>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[uint8]`. -/
theorem ProgressiveListU8.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList Std.U8) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.U8.Insts.Libssz_merkleHashTreeRoot
      libssz_types.U8.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList Desc.uint8 none) (.seq (l.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  have hv : alloc.vec.Vec.length l = l.val.length := rfl
  apply ProgressiveList.basic_uint inst h hl _ _ rfl 1 (fun x => x.val) (fun x => by scalar_tac) l
  · rw [basic_items_bytes_eq _ rfl]
    apply WP.spec_mono (basic_items_bytes_u8.spec (alloc.vec.Vec.deref l))
    intro out hout
    rw [hout, concatParts_uintBytes_one]
    simp [alloc.vec.Vec.deref]
  · simp

include hl in
/-- **`ProgressiveList<u16>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[uint16]`. It requires that `2` times the length fits in a `usize`: the Rust
code lays the items out as bytes. -/
theorem ProgressiveListU16.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList Std.U16)
    (hsz : 2 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.U16.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.U16.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList Desc.uint16 none) (.seq (l.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  have hv : alloc.vec.Vec.length l = l.val.length := rfl
  apply ProgressiveList.basic_uint inst h hl _ _ rfl 2 (fun x => x.val) (fun x => by scalar_tac) l
  · rw [basic_items_bytes_eq _ rfl]
    unfold libssz_merkle.basic_items_bytes
    simp only [libssz_codec.U16.Insts.LibsszEncodeSszEncode.is_fixed_size, bind_ok, ↓reduceIte]
    apply WP.spec_mono (U16.fixed_slice_to_vec.spec (alloc.vec.Vec.deref l)
      (by simp [alloc.vec.Vec.deref]; omega))
    intro out hout
    rw [hout]
    simp [alloc.vec.Vec.deref]
  · exact hsz

include hl in
/-- **`ProgressiveList<u32>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[uint32]`. It requires that `4` times the length fits in a `usize`: the Rust
code lays the items out as bytes. -/
theorem ProgressiveListU32.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList Std.U32)
    (hsz : 4 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.U32.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.U32.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList Desc.uint32 none) (.seq (l.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  have hv : alloc.vec.Vec.length l = l.val.length := rfl
  apply ProgressiveList.basic_uint inst h hl _ _ rfl 4 (fun x => x.val) (fun x => by scalar_tac) l
  · rw [basic_items_bytes_eq _ rfl]
    unfold libssz_merkle.basic_items_bytes
    simp only [libssz_codec.U32.Insts.LibsszEncodeSszEncode.is_fixed_size, bind_ok, ↓reduceIte]
    apply WP.spec_mono (U32.fixed_slice_to_vec.spec (alloc.vec.Vec.deref l)
      (by simp [alloc.vec.Vec.deref]; omega))
    intro out hout
    rw [hout]
    simp [alloc.vec.Vec.deref]
  · exact hsz

include hl in
/-- **`ProgressiveList<u128>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[uint128]`. It requires that `16` times the length fits in a `usize`: the Rust
code lays the items out as bytes. -/
theorem ProgressiveListU128.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList Std.U128)
    (hsz : 16 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.U128.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.U128.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList Desc.uint128 none) (.seq (l.val.map fun x => .uint x.val)) =
        .ok (bytes r.val) ⦄ := by
  have hv : alloc.vec.Vec.length l = l.val.length := rfl
  apply ProgressiveList.basic_uint inst h hl _ _ rfl 16 (fun x => x.val) (fun x => by scalar_tac) l
  · rw [basic_items_bytes_eq _ rfl]
    unfold libssz_merkle.basic_items_bytes
    simp only [libssz_codec.U128.Insts.LibsszEncodeSszEncode.is_fixed_size, bind_ok, ↓reduceIte]
    apply WP.spec_mono (U128.fixed_slice_to_vec.spec (alloc.vec.Vec.deref l)
      (by simp [alloc.vec.Vec.deref]; omega))
    intro out hout
    rw [hout]
    simp [alloc.vec.Vec.deref]
  · exact hsz

include hl in
/-- **`ProgressiveList<bool>`**: the `hash_tree_root` is EthLib's for
`ProgressiveList[boolean]`, one byte per item. -/
theorem ProgressiveListBool.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList Bool) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.Bool.Insts.Libssz_merkleHashTreeRoot
      libssz_codec.Bool.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList .bool none) (.seq (l.val.map .bool)) =
        .ok (bytes r.val) ⦄ := by
  set C := concatParts (l.val.map boolByte) with hC
  have hCs : C.size = l.length := by
    rw [hC, concatParts_size 1 _ (by
      intro p hp
      obtain ⟨ b, _, rfl ⟩ := List.mem_map.mp hp
      cases b <;> rfl)]
    simp
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := usize_max_ge
  have hlen : l.length ≤ Usize.max := by scalar_tac
  apply WP.spec_mono (ProgressiveList.basic_rust inst h hl _ _ rfl l C ?_ ?_)
  · intro r hr
    rw [hashTreeRoot_progressiveList_basic .bool rfl rfl _ _ (serializeEach_bool l.val),
      packElements_concat, ← hC, List.length_map, hr]
  · rw [basic_items_bytes_eq _ rfl]
    unfold libssz_merkle.basic_items_bytes
    simp only [libssz_codec.Bool.Insts.LibsszEncodeSszEncode.is_fixed_size, bind_ok,
      ↓reduceIte]
    simp only [libssz_codec.Bool.Insts.LibsszEncodeSszEncode.fixed_size, bind_ok]
    step as ⟨ i2, hi2 ⟩
    unfold libssz_codec.Bool.Insts.LibsszEncodeSszEncode.ssz_append_fixed_slice
    simp only [step_simps, alloc.vec.Vec.reserve, bind_ok]
    apply WP.spec_mono (Bool.encode_loop.spec (alloc.vec.Vec.deref l)
      (alloc.vec.Vec.with_capacity U8 i2) 0#usize (by simp)
      (by
        have hw : (alloc.vec.Vec.with_capacity U8 i2).val = [] := by
          simp [alloc.vec.Vec.with_capacity]
        rw [alloc.vec.Vec.length, hw]
        simp [alloc.vec.Vec.deref]))
    intro buf' hbuf'
    rw [hbuf', hC]
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.with_capacity]
    rfl
  · rw [hCs]
    simp only [chunksForBytes, bytesPerChunk]
    omega

end Roots

end Libssz.SszTypes
