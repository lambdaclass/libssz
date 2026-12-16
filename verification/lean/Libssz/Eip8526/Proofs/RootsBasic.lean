module
public import Libssz.Eip8526.Proofs.Roots
public import Libssz.Eip8526.Proofs.MixIn
@[expose] public section

/-!
# The roots of the examples with packed basic values, and their binding

Vectors A and B of the EIP, a vector of `uint256`, vector G, list F, a byte list and a progressive
list of `uint64` (`crates/ssz-merkle/src/verif_example_8526.rs`). Their roots go through the glue
of `types.rs` and `mod.rs`: the chunk limit of a sequence of basic values
(`basic_chunk_limit`, `chunk_count_basic_40`), whole-element packing then a bounded or
progressive tree (`merkleize_basic_40`, `merkleize_basic_progressive_40`), the strategies'
`items_root`, and `vector_root_40`, `list_root_40` and `progressive_list_root_40`.

Each root is EthLib's `hashTreeRoot8526` of the encoded value, and each `*.binding` theorem gives,
for two values with the same Rust root, that they are equal or that their commitment trees give
an 80-byte SHAKE256/320 collision. `combine40` stays opaque.

The packing theorems need `values.length + 40 ≤ Usize.max` (the index arithmetic of the last
chunk); it holds for the fixed sizes and limits here, and is a hypothesis of the progressive list,
which has no limit. No slice of `u64` in memory comes close to it.
-/

open Aeneas Aeneas.Std Result
open libssz_eip8526
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Eip8526

/-! ## The glue of `types.rs` and `mod.rs` -/

theorem chunk_count_basic_40.spec_of {T : Type} (inst : merkle8526.types.Basic40 T)
    (size : Std.Usize) (hsize : inst.SIZE = ok size) (h0 : 0 < size.val) (h40 : size.val ≤ 40)
    (count : Std.Usize) :
    merkle8526.chunk_count_basic_40 inst count ⦃ r =>
      r.val = (count.val + 40 / size.val - 1) / (40 / size.val) ⦄ := by
  unfold merkle8526.chunk_count_basic_40
  rw [hsize]
  simp only [bind_ok]
  step as ⟨ q, hq ⟩
  have hq0 : 0 < q.val := by
    rw [hq]; exact Nat.div_pos h40 h0
  step with merkle8526.ceil_div.spec count q hq0 as ⟨ r, hr ⟩
  rw [hr, hq]


theorem basic_chunk_limit.spec_of {T : Type} (inst : merkle8526.types.Basic40 T)
    (size : Std.Usize) (hsize : inst.SIZE = ok size) (h0 : 0 < size.val) (h40 : size.val ≤ 40)
    (len : Std.Usize) (limit : Option Std.Usize) :
    merkle8526.types.basic_chunk_limit inst len limit ⦃ r =>
      match limit with
      | none => ∃ c : Std.Usize, r = .Ok (some c) ∧
          c.val = (len.val + 40 / size.val - 1) / (40 / size.val)
      | some l =>
        if l.val < len.val then r = .Err .LengthExceedsLimit
        else ∃ c : Std.Usize, r = .Ok (some c) ∧
          c.val = (l.val + 40 / size.val - 1) / (40 / size.val) ⦄ := by
  unfold merkle8526.types.basic_chunk_limit
  rcases limit with _ | l
  · simp only
    step with chunk_count_basic_40.spec_of inst size hsize h0 h40 len as ⟨ c, hc ⟩
    exact ⟨ c, rfl, hc ⟩
  · simp only
    by_cases hlt : l.val < len.val
    · have : len > l := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok, hlt]
    · have : ¬ len > l := by scalar_tac
      simp only [this, ↓reduceIte, hlt]
      step with chunk_count_basic_40.spec_of inst size hsize h0 h40 l as ⟨ c, hc ⟩
      exact ⟨ c, rfl, hc ⟩

theorem merkleize_basic_40.spec_of {T : Type} (inst : merkle8526.types.Basic40 T)
    (values : Slice T) (limit : Option Std.Usize) (P : Array Bytes → Prop)
    (hpack : merkle8526.pack_basic_40 inst values ⦃ r =>
      ∃ v, r = .Ok v ∧ P (chunksOf v.val) ⦄) :
    merkle8526.merkleize_basic_40 inst values limit ⦃ r =>
      ∃ c, P c ∧
        Agrees40 r (Eip8526.merkleizeBoundedUnchecked40 c (limit.map (·.val))) ⦄ := by
  unfold merkle8526.merkleize_basic_40
  step with hpack as ⟨ r, v, hr, hv ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with merkle8526.merkleize_40.spec as ⟨ r2, hagree, _ ⟩
  refine ⟨ chunksOf v.val, hv, ?_ ⟩
  simpa [alloc.vec.Vec.deref, merkleizeBounded40_nodes] using hagree

theorem merkleize_basic_progressive_40.spec_of {T : Type} (inst : merkle8526.types.Basic40 T)
    (values : Slice T) (P : Array Bytes → Prop)
    (hpack : merkle8526.pack_basic_40 inst values ⦃ r =>
      ∃ v, r = .Ok v ∧ P (chunksOf v.val) ⦄) :
    merkle8526.merkleize_basic_progressive_40 inst values ⦃ r =>
      ∃ c root, P c ∧ r = .Ok root ∧
        bytes root.val = Eip8526.merkleizeProgressiveUnchecked40 c.toList ⦄ := by
  unfold merkle8526.merkleize_basic_progressive_40
  step with hpack as ⟨ r, v, hr, hv ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with merkle8526.merkleize_progressive_40.spec as ⟨ r2, hagree, root, hroot ⟩
  subst hroot
  refine ⟨ chunksOf v.val, root, hv, rfl, ?_ ⟩
  have h : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  rw [h, merkleizeProgressive40_nodes] at hagree
  simpa [Agrees40] using hagree.symm

/-- The bounded tree of `chunks` is defined when they fit. -/
private theorem merkleizeBoundedUnchecked40_ok_of_le (c : Array Bytes) (cap : Nat) (h : c.size ≤ cap) :
    ∃ x, Eip8526.merkleizeBoundedUnchecked40 c (some cap) = .ok x := by
  have : ¬ cap < c.size := by omega
  exact ⟨ _, by simp [Eip8526.merkleizeBoundedUnchecked40, this, Bind.bind, Except.bind,
    Pure.pure, Except.pure]; rfl ⟩


theorem dense_items_root_none.spec_of {T : Type} (inst : merkle8526.types.Basic40 T)
    (size : Std.Usize) (hsize : inst.SIZE = ok size) (h0 : 0 < size.val) (h40 : size.val ≤ 40)
    (items : Slice T) (P : Array Bytes → Prop)
    (hpack : merkle8526.pack_basic_40 inst items ⦃ r =>
      ∃ v, r = .Ok v ∧ P (chunksOf v.val) ⦄) :
    merkle8526.types.DenseBasic.Insts.Libssz_merkleMerkle8526TypesStrategy40.items_root inst
      items none ⦃ r => ∃ c, P c ∧ Agrees40 r (Eip8526.merkleizeBoundedUnchecked40 c
          (some ((items.val.length + 40 / size.val - 1) / (40 / size.val)))) ⦄ := by
  unfold merkle8526.types.DenseBasic.Insts.Libssz_merkleMerkle8526TypesStrategy40.items_root
  step with basic_chunk_limit.spec_of inst size hsize h0 h40 (Slice.len items) none
    as ⟨ r1, h1 ⟩
  obtain ⟨ c, rfl, hc ⟩ := h1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with merkleize_basic_40.spec_of inst items (some c) P hpack as ⟨ r, c', hP, hag ⟩
  refine ⟨ c', hP, ?_ ⟩
  simpa [hc] using hag

theorem dense_items_root_some.spec_of {T : Type} (inst : merkle8526.types.Basic40 T)
    (size : Std.Usize) (hsize : inst.SIZE = ok size) (h0 : 0 < size.val) (h40 : size.val ≤ 40)
    (items : Slice T) (l : Std.Usize) (P : Array Bytes → Prop)
    (hpack : merkle8526.pack_basic_40 inst items ⦃ r =>
      ∃ v, r = .Ok v ∧ P (chunksOf v.val) ⦄) :
    merkle8526.types.DenseBasic.Insts.Libssz_merkleMerkle8526TypesStrategy40.items_root inst
      items (some l) ⦃ r =>
      (l.val < items.val.length → r = .Err .LengthExceedsLimit) ∧
      (items.val.length ≤ l.val → ∃ c, P c ∧
        Agrees40 r (Eip8526.merkleizeBoundedUnchecked40 c
          (some ((l.val + 40 / size.val - 1) / (40 / size.val))))) ⦄ := by
  unfold merkle8526.types.DenseBasic.Insts.Libssz_merkleMerkle8526TypesStrategy40.items_root
  step with basic_chunk_limit.spec_of inst size hsize h0 h40 (Slice.len items) (some l)
    as ⟨ r1, h1 ⟩
  have hlen : (Slice.len items).val = items.val.length := by simp
  by_cases hlt : l.val < items.val.length
  · simp only [hlen, hlt, ↓reduceIte] at h1
    subst h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨ fun _ => by simp, fun h => absurd h (by omega) ⟩
  · simp only [hlen, hlt, ↓reduceIte] at h1
    obtain ⟨ c, rfl, hc ⟩ := h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with merkleize_basic_40.spec_of inst items (some c) P hpack as ⟨ r, c', hP, hag ⟩
    exact ⟨ fun h => absurd h hlt, fun _ => ⟨ c', hP, by simpa [hc] using hag ⟩ ⟩

/-- Past the limit, `items_root` refuses before packing anything. -/
theorem dense_items_root_over.spec {T : Type} (inst : merkle8526.types.Basic40 T)
    (items : Slice T) (l : Std.Usize) (hlt : l.val < items.val.length) :
    merkle8526.types.DenseBasic.Insts.Libssz_merkleMerkle8526TypesStrategy40.items_root inst
      items (some l) ⦃ r => r = .Err .LengthExceedsLimit ⦄ := by
  unfold merkle8526.types.DenseBasic.Insts.Libssz_merkleMerkle8526TypesStrategy40.items_root
    merkle8526.types.basic_chunk_limit
  have : Slice.len items > l := by scalar_tac
  simp only [this, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]

/-- The two strategies of basic values compute their roots the same way. -/
theorem wide_items_root_eq {T : Type} (inst : merkle8526.types.Basic40 T) :
    merkle8526.types.WideBasic.Insts.Libssz_merkleMerkle8526TypesStrategy40.items_root inst =
      merkle8526.types.DenseBasic.Insts.Libssz_merkleMerkle8526TypesStrategy40.items_root inst :=
  rfl


private theorem basic_size_u8 :
    merkle8526.types.Basic40.SIZE U8.Insts.Libssz_merkleMerkle8526TypesBasic40 = ok 1#usize := by
  dsimp only
  unfold U8.Insts.Libssz_merkleMerkle8526TypesBasic40.SIZE; rfl

private theorem basic_size_u64 :
    merkle8526.types.Basic40.SIZE U64.Insts.Libssz_merkleMerkle8526TypesBasic40 = ok 8#usize := by
  dsimp only
  unfold U64.Insts.Libssz_merkleMerkle8526TypesBasic40.SIZE; rfl

private theorem basic_size_u128 :
    merkle8526.types.Basic40.SIZE U128.Insts.Libssz_merkleMerkle8526TypesBasic40 = ok 16#usize := by
  dsimp only
  unfold U128.Insts.Libssz_merkleMerkle8526TypesBasic40.SIZE; rfl

private theorem basic_size_u256 :
    merkle8526.types.Basic40.SIZE
      merkle8526.types.Uint256.Insts.Libssz_merkleMerkle8526TypesBasic40 = ok 32#usize := by
  dsimp only
  unfold merkle8526.types.Uint256.Insts.Libssz_merkleMerkle8526TypesBasic40.SIZE; rfl

/-! ## Vector A: `Vector[uint64, 6]` -/

private theorem itemsPerChunk40_u64 : Eip8526.itemsPerChunk40 (.uint 8) = .ok 5 := rfl

private theorem chunksForBasic40_u64_6 : Eip8526.chunksForBasic40 (.uint 8) 6 = .ok 2 := rfl

/-- **Vector A**: the root of `Vector[uint64, 6]`, always defined. -/
@[step]
theorem verif_example_8526.vector_a_root.spec (values : Array Std.U64 6#usize) :
    verif_example_8526.vector_a_root values ⦃ r => ∃ root, r = .Ok root ∧
      Eip8526.hashTreeRoot8526 (.vector (.uint 8) 6) (vecAV values) = .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.vector_a_root merkle8526.types.vector_root_40
  simp only [lift, bind_ok, core.slice.Slice.is_empty]
  have hlen : values.val.length = 6 := by simp
  have hs : (Array.to_slice values).val = values.val := by simp [Array.to_slice]
  simp only [Slice.length, hs, hlen, OfNat.ofNat_ne_zero, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  have hpack := merkle8526.pack_basic_40.u64_spec (Array.to_slice values)
    (by simp only [Slice.length, hs, hlen]; scalar_tac)
  simp only [hs] at hpack
  step with dense_items_root_none.spec_of U64.Insts.Libssz_merkleMerkle8526TypesBasic40 8#usize
    basic_size_u64
    (by decide) (by decide) (Array.to_slice values)
    (fun c => Eip8526.packBasic40 (.uint 8) (values.val.map fun x => .uint x.val) = .ok c)
    hpack as ⟨ r, c, hc, hag ⟩
  simp only [hs, hlen] at hag
  have hsize : c.size = 2 := by
    rw [Eip8526.packBasic40_size itemsPerChunk40_u64 hc]; simp [hlen]
  obtain ⟨ x, hx ⟩ := merkleizeBoundedUnchecked40_ok_of_le c 2 (by omega)
  have hag' : Agrees40 r (Eip8526.merkleizeBoundedUnchecked40 c (some 2)) := by
    simpa using hag
  obtain ⟨ root, hr, hxr ⟩ := agrees40_ok hag' hx
  refine ⟨ root, hr, ?_ ⟩
  rw [vecAV, htr_vector_basic (vs := values.val.map u64V) rfl rfl (by simp [hlen]) hc
    chunksForBasic40_u64_6, hx, hxr]


/-! ## Vector B: `Vector[uint128, 5]` -/

private theorem itemsPerChunk40_u128 : Eip8526.itemsPerChunk40 (.uint 16) = .ok 2 := rfl

private theorem chunksForBasic40_u128_5 : Eip8526.chunksForBasic40 (.uint 16) 5 = .ok 3 := rfl

/-- **Vector B**: the root of `Vector[uint128, 5]`, always defined. -/
@[step]
theorem verif_example_8526.vector_b_root.spec (values : Array Std.U128 5#usize) :
    verif_example_8526.vector_b_root values ⦃ r => ∃ root, r = .Ok root ∧
      Eip8526.hashTreeRoot8526 (.vector (.uint 16) 5) (vecBV values) =
        .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.vector_b_root merkle8526.types.vector_root_40
  simp only [lift, bind_ok, core.slice.Slice.is_empty]
  have hlen : values.val.length = 5 := by simp
  have hs : (Array.to_slice values).val = values.val := by simp [Array.to_slice]
  simp only [Slice.length, hs, hlen, OfNat.ofNat_ne_zero, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [wide_items_root_eq]
  have hpack := merkle8526.pack_basic_40.u128_spec (Array.to_slice values)
    (by simp only [Slice.length, hs, hlen]; scalar_tac)
  simp only [hs] at hpack
  step with dense_items_root_none.spec_of U128.Insts.Libssz_merkleMerkle8526TypesBasic40 16#usize
    basic_size_u128 (by decide) (by decide) (Array.to_slice values)
    (fun c => Eip8526.packBasic40 (.uint 16) (values.val.map fun x => .uint x.val) = .ok c)
    hpack as ⟨ r, c, hc, hag ⟩
  simp only [hs, hlen] at hag
  have hsize : c.size = 3 := by
    rw [Eip8526.packBasic40_size itemsPerChunk40_u128 hc]; simp [hlen]
  obtain ⟨ x, hx ⟩ := merkleizeBoundedUnchecked40_ok_of_le c 3 (by omega)
  have hag' : Agrees40 r (Eip8526.merkleizeBoundedUnchecked40 c (some 3)) := by
    simpa using hag
  obtain ⟨ root, hr, hxr ⟩ := agrees40_ok hag' hx
  refine ⟨ root, hr, ?_ ⟩
  rw [vecBV, htr_vector_basic (vs := values.val.map uV) rfl rfl (by simp [hlen]) hc
    chunksForBasic40_u128_5, hx, hxr]

/-! ## `Vector[uint256, 3]` -/

/-- The vector of `uint256` as a `Value`: each value read little-endian. -/
def vecU256V (v : Array merkle8526.types.Uint256 3#usize) : Value :=
  .seq (v.val.map fun x => .uint (uint256Val x))

private theorem itemsPerChunk40_u256 : Eip8526.itemsPerChunk40 (.uint 32) = .ok 1 := rfl

private theorem chunksForBasic40_u256_3 : Eip8526.chunksForBasic40 (.uint 32) 3 = .ok 3 := rfl

/-- **`Vector[uint256, 3]`**: one value to a chunk, then 8 zero bytes; always defined. -/
@[step]
theorem verif_example_8526.vector_u256_root.spec (values : Array merkle8526.types.Uint256 3#usize) :
    verif_example_8526.vector_u256_root values ⦃ r => ∃ root, r = .Ok root ∧
      Eip8526.hashTreeRoot8526 (.vector (.uint 32) 3) (vecU256V values) =
        .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.vector_u256_root merkle8526.types.vector_root_40
  simp only [lift, bind_ok, core.slice.Slice.is_empty]
  have hlen : values.val.length = 3 := by simp
  have hs : (Array.to_slice values).val = values.val := by simp [Array.to_slice]
  simp only [Slice.length, hs, hlen, OfNat.ofNat_ne_zero, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [wide_items_root_eq]
  have hpack := merkle8526.pack_basic_40.u256_spec (Array.to_slice values)
    (by simp only [Slice.length, hs, hlen]; scalar_tac)
  simp only [hs] at hpack
  step with dense_items_root_none.spec_of
    merkle8526.types.Uint256.Insts.Libssz_merkleMerkle8526TypesBasic40 32#usize
    basic_size_u256 (by decide) (by decide) (Array.to_slice values)
    (fun c => Eip8526.packBasic40 (.uint 32) (values.val.map fun x => .uint (uint256Val x)) =
      .ok c)
    hpack as ⟨ r, c, hc, hag ⟩
  simp only [hs, hlen] at hag
  have hsize : c.size = 3 := by
    rw [Eip8526.packBasic40_size itemsPerChunk40_u256 hc]; simp [hlen]
  obtain ⟨ x, hx ⟩ := merkleizeBoundedUnchecked40_ok_of_le c 3 (by omega)
  have hag' : Agrees40 r (Eip8526.merkleizeBoundedUnchecked40 c (some 3)) := by
    simpa using hag
  obtain ⟨ root, hr, hxr ⟩ := agrees40_ok hag' hx
  refine ⟨ root, hr, ?_ ⟩
  rw [vecU256V, htr_vector_basic rfl rfl (by simp [hlen]) hc chunksForBasic40_u256_3, hx, hxr]

/-! ## Vector G: `uint64` -/

/-- **Vector G**: the root of a `uint64`, always defined. -/
@[step]
theorem verif_example_8526.basic_g_root.spec (value : Std.U64) :
    verif_example_8526.basic_g_root value ⦃ r => ∃ root, r = .Ok root ∧
      Eip8526.hashTreeRoot8526 (.uint 8) (uV value) = .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.basic_g_root
  exact U64.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40.spec value


/-! ## Lists: the length mixed in -/

/-- What `mixInLength40` gives back: the length word, then the parent of the root and it. -/
private theorem mixInLength40_ok_inv {root : Bytes} {count : Nat} {out : Bytes}
    (h : Eip8526.mixInLength40 root count = .ok out) :
    ∃ w, Eip8526.lengthWord40 count = .ok w ∧ out = Eip8526.mixIn40 root w := by
  cases hc : Eip8526.checkChunk40 root with
  | error e =>
    simp only [Eip8526.mixInLength40, hc, Bind.bind, Except.bind] at h
    exact absurd h (by simp)
  | ok _ =>
    cases hw : Eip8526.lengthWord40 count with
    | error e =>
      simp only [Eip8526.mixInLength40, hc, hw, Bind.bind, Except.bind] at h
      exact absurd h (by simp)
    | ok w =>
      simp only [Eip8526.mixInLength40, hc, hw, Bind.bind, Except.bind, Pure.pure, Except.pure,
        Except.ok.injEq] at h
      exact ⟨ w, rfl, h.symm ⟩

/-- The root of a list from Rust: the bounded tree, then the length. -/
private theorem list_root_of {r : core.result.Result Node merkle8526.Merkle40Error} {c : Array Bytes}
    {cap : Nat} (hag : Agrees40 r (Eip8526.merkleizeBoundedUnchecked40 c (some cap)))
    (hsize : c.size ≤ cap) :
    ∃ root, r = .Ok root ∧
      Eip8526.merkleizeBoundedUnchecked40 c (some cap) = .ok (bytes root.val) := by
  obtain ⟨ x, hx ⟩ := merkleizeBoundedUnchecked40_ok_of_le c cap hsize
  obtain ⟨ root, hr, hxr ⟩ := agrees40_ok hag hx
  exact ⟨ root, hr, by rw [hx, hxr] ⟩

/-! ## List F: `List[uint64, 9]` -/

private theorem chunksForBasic40_u64_9 : Eip8526.chunksForBasic40 (.uint 8) 9 = .ok 2 := rfl

/-- **List F**: the root of `List[uint64, 9]`, or `LengthExceedsLimit` past 9 values. -/
@[step]
theorem verif_example_8526.list_f_root.spec (values : Slice Std.U64) :
    verif_example_8526.list_f_root values ⦃ r =>
      (values.length ≤ 9 → ∃ root, r = .Ok root ∧
        Eip8526.hashTreeRoot8526 (.list (.uint 8) 9) (u64sV values) = .ok (bytes root.val)) ∧
      (9 < values.length → r = .Err .LengthExceedsLimit) ⦄ := by
  unfold verif_example_8526.list_f_root merkle8526.types.list_root_40
  simp only
  by_cases hle : values.length ≤ 9
  · simp only [Slice.length] at hle
    have hpack := merkle8526.pack_basic_40.u64_spec values (by scalar_tac)
    step with dense_items_root_some.spec_of U64.Insts.Libssz_merkleMerkle8526TypesBasic40 8#usize
      basic_size_u64 (by decide) (by decide) values 9#usize
      (fun c => Eip8526.packBasic40 (.uint 8) (values.val.map fun x => .uint x.val) = .ok c)
      hpack as ⟨ r, _, hsome ⟩
    obtain ⟨ c, hc, hag ⟩ := hsome (by simpa using hle)
    have hsize : c.size ≤ 2 := by
      rw [Eip8526.packBasic40_size itemsPerChunk40_u64 hc]; simp; omega
    obtain ⟨ root, hr, hroot ⟩ := list_root_of (cap := 2) (by simpa using hag) hsize
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with merkle8526.mix_in_length_40.spec as ⟨ out, hout ⟩
    obtain ⟨ w, hw, hwo ⟩ := mixInLength40_ok_inv hout
    refine ⟨ fun _ => ⟨ out, rfl, ?_ ⟩,
      fun h => absurd hle (by simp only [Slice.length] at h; omega) ⟩
    rw [u64sV, htr_list_basic (vs := values.val.map uV) rfl rfl (by simpa using hle) hc
      chunksForBasic40_u64_9 (by simpa using hw), hroot]
    simp [Bind.bind, Except.bind, Pure.pure, Except.pure, hwo]
  · have hlt : (9#usize).val < values.val.length := by simp only [Slice.length] at hle; simp; omega
    step with dense_items_root_over.spec U64.Insts.Libssz_merkleMerkle8526TypesBasic40 values
      9#usize hlt as ⟨ r, hr ⟩
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨ fun h => absurd h hle, fun _ => trivial ⟩


/-! ## `ByteList[100]` -/

private theorem packBytes40_size_eq (d : Bytes) :
    (Eip8526.packBytes40 d).size = (d.size + 39) / 40 := by
  simp [Eip8526.packBytes40, Eip8526.chunksForBytes40]

/-- **`ByteList[100]`**: the root `Shake<SszList<u8, 100>>` computes, or `LengthExceedsLimit`
past 100 bytes. -/
@[step]
theorem verif_example_8526.byte_list_root.spec (data : Slice Std.U8) :
    verif_example_8526.byte_list_root data ⦃ r =>
      (data.length ≤ 100 → ∃ root, r = .Ok root ∧
        Eip8526.hashTreeRoot8526 (.byteList 100) (.bytes (bytes data.val)) =
          .ok (bytes root.val)) ∧
      (100 < data.length → r = .Err .LengthExceedsLimit) ⦄ := by
  unfold verif_example_8526.byte_list_root merkle8526.types.list_root_40
  simp only
  by_cases hle : data.length ≤ 100
  · simp only [Slice.length] at hle
    have hpack := merkle8526.pack_basic_40.u8_spec data (by scalar_tac)
    step with dense_items_root_some.spec_of U8.Insts.Libssz_merkleMerkle8526TypesBasic40 1#usize
      basic_size_u8 (by decide) (by decide) data 100#usize
      (fun c => c = Eip8526.packBytes40 (bytes data.val)) hpack as ⟨ r, _, hsome ⟩
    have hag := hsome (by simpa using hle)
    have hsize : (Eip8526.packBytes40 (bytes data.val)).size ≤ 3 := by
      rw [packBytes40_size_eq]; simp; omega
    obtain ⟨ root, hr, hroot ⟩ := list_root_of (cap := 3) (by simpa using hag) hsize
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with merkle8526.mix_in_length_40.spec as ⟨ out, hout ⟩
    obtain ⟨ w, hw, hwo ⟩ := mixInLength40_ok_inv hout
    refine ⟨ fun _ => ⟨ out, rfl, ?_ ⟩,
      fun h => absurd hle (by simp only [Slice.length] at h; omega) ⟩
    rw [htr_byteList (by simpa using hle) (by simpa using hw),
      show Eip8526.chunksForBytes40 100 = 3 from rfl, hroot]
    simp [Bind.bind, Except.bind, Pure.pure, Except.pure, hwo]
  · have hlt : (100#usize).val < data.val.length := by
      simp only [Slice.length] at hle; simp; omega
    step with dense_items_root_over.spec U8.Insts.Libssz_merkleMerkle8526TypesBasic40 data
      100#usize hlt as ⟨ r, hr ⟩
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨ fun h => absurd h hle, fun _ => trivial ⟩

/-! ## `ProgressiveList[uint64]` -/

/-- **`ProgressiveList[uint64]`**: the progressive tree of the packed values, then the length. -/
@[step]
theorem verif_example_8526.progressive_list_root.spec (values : Slice Std.U64)
    (hlen : values.length + 40 ≤ Usize.max) :
    verif_example_8526.progressive_list_root values ⦃ r => ∃ root, r = .Ok root ∧
      Eip8526.hashTreeRoot8526 (.progressiveList (.uint 8) none) (u64sV values) =
        .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.progressive_list_root merkle8526.types.progressive_list_root_40
  simp only
  unfold
    merkle8526.types.DenseBasic.Insts.Libssz_merkleMerkle8526TypesStrategy40.items_root_progressive
  have hpack := merkle8526.pack_basic_40.u64_spec values hlen
  step with merkleize_basic_progressive_40.spec_of U64.Insts.Libssz_merkleMerkle8526TypesBasic40
    values (fun c => Eip8526.packBasic40 (.uint 8) (values.val.map fun x => .uint x.val) = .ok c)
    hpack as ⟨ r, c, root, hc, hr, hroot ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with merkle8526.mix_in_length_40.spec as ⟨ out, hout ⟩
  obtain ⟨ w, hw, hwo ⟩ := mixInLength40_ok_inv hout
  refine ⟨ out, rfl, ?_ ⟩
  rw [u64sV, htr_progressiveList_basic (vs := values.val.map uV) rfl rfl hc
    (by simpa using hw), hwo, hroot]


/-! ## Binding -/

/-- Little-endian reading is injective on byte lists of one length. -/
private theorem leValue_u8_inj : ∀ {l m : List Std.U8}, l.length = m.length →
    Libssz.Proofs.leValue UScalar.val l = Libssz.Proofs.leValue UScalar.val m → l = m
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: m, hlen, h => by
    have ha : a.val < 256 := by scalar_tac
    have hb : b.val < 256 := by scalar_tac
    simp only [Libssz.Proofs.leValue, List.foldr_cons] at h
    have h1 : a.val = b.val := by omega
    have h2 : Libssz.Proofs.leValue UScalar.val l = Libssz.Proofs.leValue UScalar.val m := by
      simp only [Libssz.Proofs.leValue]; omega
    rw [UScalar.eq_of_val_eq h1, leValue_u8_inj (by simpa using hlen) h2]

/-- Little-endian reading of `k` bytes is below `256 ^ k`. -/
private theorem leValue_u8_lt : ∀ (l : List Std.U8),
    Libssz.Proofs.leValue UScalar.val l < 256 ^ l.length
  | [] => by simp [Libssz.Proofs.leValue]
  | a :: l => by
    have ha : a.val < 256 := by scalar_tac
    have ih := leValue_u8_lt l
    simp only [Libssz.Proofs.leValue, List.foldr_cons, List.length_cons] at ih ⊢
    rw [Nat.pow_succ]
    have : 256 * Libssz.Proofs.leValue UScalar.val l + 256 ≤ 256 * 256 ^ l.length := by
      simp only [Libssz.Proofs.leValue]; omega
    simp only [Libssz.Proofs.leValue] at this
    calc a.val + 256 * List.foldr (fun b acc => b.val + 256 * acc) 0 l
        < 256 * List.foldr (fun b acc => b.val + 256 * acc) 0 l + 256 := by omega
      _ ≤ 256 * 256 ^ l.length := this
      _ = 256 ^ l.length * 256 := Nat.mul_comm _ _

theorem uint256Val_inj {x y : merkle8526.types.Uint256} (h : uint256Val x = uint256Val y) :
    x = y := by
  have hx : (x : Std.Array Std.U8 32#usize).val.length = 32 := by simp
  have hy : (y : Std.Array Std.U8 32#usize).val.length = 32 := by simp
  exact Aeneas.Std.Array.ext (α := Std.U8) (n := 32#usize) x y
    (leValue_u8_inj (by rw [hx, hy]) h)

theorem uint256Val_lt (x : merkle8526.types.Uint256) : uint256Val x < 2 ^ (8 * 32) := by
  have hx : (x : Std.Array Std.U8 32#usize).val.length = 32 := by simp
  have := leValue_u8_lt (x : Std.Array Std.U8 32#usize).val
  rw [hx] at this
  unfold uint256Val
  calc _ < 256 ^ 32 := this
    _ = 2 ^ (8 * 32) := by norm_num

theorem vecU256V_inj (v w : Array merkle8526.types.Uint256 3#usize)
    (h : vecU256V v = vecU256V w) : v = w := by
  unfold vecU256V at h
  injection h with h
  exact Aeneas.Std.Array.ext v w (map_inj (fun _ _ hxy => by
    injection hxy with hxy; exact uint256Val_inj hxy) h)

theorem fits_vecU256 (v : Array merkle8526.types.Uint256 3#usize) :
    Fits (.vector (.uint 32) 3) (vecU256V v) := by
  refine .vector (by simp) ?_
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨ y, _, rfl ⟩ := hx
  exact .uint (uint256Val_lt y)

/-- The byte list as a `Value`. -/
def byteListV (d : Slice Std.U8) : Value := .bytes (bytes d.val)

theorem byteListV_inj (d e : Slice Std.U8) (h : byteListV d = byteListV e) : d = e := by
  unfold byteListV at h
  injection h with h
  exact Slice.ext d e (Verify.bytes_inj h)

/-- **Binding of vector A.** -/
theorem verif_example_8526.vector_a_root.binding {v w : Array Std.U64 6#usize} {root : Node}
    (hv : verif_example_8526.vector_a_root v = ok (.Ok root))
    (hw : verif_example_8526.vector_a_root w = ok (.Ok root)) :
    v = w ∨ Collides40 (.vector (.uint 8) 6) (vecAV v) (vecAV w) :=
  binding_of_total verif_example_8526.vector_a_root.spec vecAV_inj vecA_wf fits_vecA hv hw

/-- **Binding of vector B.** -/
theorem verif_example_8526.vector_b_root.binding {v w : Array Std.U128 5#usize} {root : Node}
    (hv : verif_example_8526.vector_b_root v = ok (.Ok root))
    (hw : verif_example_8526.vector_b_root w = ok (.Ok root)) :
    v = w ∨ Collides40 (.vector (.uint 16) 5) (vecBV v) (vecBV w) :=
  binding_of_total verif_example_8526.vector_b_root.spec vecBV_inj vecB_wf fits_vecB hv hw

/-- **Binding of `Vector[uint256, 3]`.** -/
theorem verif_example_8526.vector_u256_root.binding {v w : Array merkle8526.types.Uint256 3#usize}
    {root : Node}
    (hv : verif_example_8526.vector_u256_root v = ok (.Ok root))
    (hw : verif_example_8526.vector_u256_root w = ok (.Ok root)) :
    v = w ∨ Collides40 (.vector (.uint 32) 3) (vecU256V v) (vecU256V w) :=
  binding_of_total verif_example_8526.vector_u256_root.spec vecU256V_inj vecU256_wf fits_vecU256
    hv hw

/-- **Binding of vector G.** -/
theorem verif_example_8526.basic_g_root.binding {x y : Std.U64} {root : Node}
    (hx : verif_example_8526.basic_g_root x = ok (.Ok root))
    (hy : verif_example_8526.basic_g_root y = ok (.Ok root)) :
    x = y ∨ Collides40 (.uint 8) (uV x) (uV y) :=
  binding_of_total verif_example_8526.basic_g_root.spec (fun _ _ h => uV_inj h) uint8_wf
    (fun z => fits_uV 8 (by simp [UScalarTy.numBits]) z) hx hy

/-- **Binding of list F**: two lists with the same root (so both of at most 9 values). -/
theorem verif_example_8526.list_f_root.binding {s t : Slice Std.U64} {root : Node}
    (hs : verif_example_8526.list_f_root s = ok (.Ok root))
    (ht : verif_example_8526.list_f_root t = ok (.Ok root)) :
    s = t ∨ Collides40 (.list (.uint 8) 9) (u64sV s) (u64sV t) :=
  binding_of_spec (dom := fun s : Slice Std.U64 => s.length ≤ 9)
    (fun z => WP.spec_mono (verif_example_8526.list_f_root.spec z) fun _ h =>
      ⟨ h.1, fun hn => ⟨ _, h.2 (by omega) ⟩ ⟩)
    u64sV_inj listF_wf (fun z hz => fits_listF z hz) hs ht

/-- **Binding of `ByteList[100]`**: two byte lists with the same root. -/
theorem verif_example_8526.byte_list_root.binding {d e : Slice Std.U8} {root : Node}
    (hd : verif_example_8526.byte_list_root d = ok (.Ok root))
    (he : verif_example_8526.byte_list_root e = ok (.Ok root)) :
    d = e ∨ Collides40 (.byteList 100) (byteListV d) (byteListV e) :=
  binding_of_spec (dom := fun d : Slice Std.U8 => d.length ≤ 100)
    (fun z => WP.spec_mono (verif_example_8526.byte_list_root.spec z) fun _ h =>
      ⟨ h.1, fun hn => ⟨ _, h.2 (by omega) ⟩ ⟩)
    byteListV_inj byteList_wf (fun z hz => .byteList (by simpa using hz)) hd he

/-- **Binding of `ProgressiveList[uint64]`.** -/
theorem verif_example_8526.progressive_list_root.binding {s t : Slice Std.U64} {root : Node}
    (hsl : s.length + 40 ≤ Usize.max) (htl : t.length + 40 ≤ Usize.max)
    (hs : verif_example_8526.progressive_list_root s = ok (.Ok root))
    (ht : verif_example_8526.progressive_list_root t = ok (.Ok root)) :
    s = t ∨ Collides40 (.progressiveList (.uint 8) none) (u64sV s) (u64sV t) := by
  have root_of : ∀ z : Slice Std.U64, z.length + 40 ≤ Usize.max →
      verif_example_8526.progressive_list_root z = ok (.Ok root) →
      Eip8526.hashTreeRoot8526 (.progressiveList (.uint 8) none) (u64sV z) =
        .ok (bytes root.val) := by
    intro z hz h
    have spec := verif_example_8526.progressive_list_root.spec z hz
    rw [h, WP.spec_ok] at spec
    obtain ⟨ r, hr, hh ⟩ := spec
    cases hr
    exact hh
  exact binding_transfer u64sV_inj plist_wf (fits_plist s) (fits_plist t) (root_of s hsl hs)
    (root_of t htl ht)

end Libssz.Eip8526
