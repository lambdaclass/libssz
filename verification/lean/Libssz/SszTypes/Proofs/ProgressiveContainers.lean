module
public import Libssz.SszTypes.Proofs.ProgressiveBits
public import EthLib.Consensus.Containers.Bid
import all Aeneas.Data.List.List
@[expose] public section

/-!
# Progressive containers

`#[ssz(progressive_container)]` (EIP-7495) derives a `hash_tree_root` that lays the field roots
on the positions of `active_fields`, with a zero node in each gap, merkleizes them
progressively, and mixes in the `active_fields` node, which the macro computes at compile time.

Its EthLib type is `.progressiveContainer active names fields`. The theorems below cover three
containers of `verif_example.rs`: one field, one field after four gaps, and the builder's bid of
gloas, with twelve fields.
-/

open Aeneas Aeneas.Std Result
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz
open Libssz.Merkle

namespace Libssz.SszTypes

/-! ## EthLib: the root of a progressive container -/

/-- The leaves of a progressive container: the next field root at each active position, and a
zero node in each gap. The lists fit when there are as many roots as active positions. -/
def slotRoots : List Bool → List Bytes → List Bytes
  | [], _ => []
  | false :: active, roots => zeroChunk :: slotRoots active roots
  | true :: active, root :: roots => root :: slotRoots active roots
  | true :: _, [] => []

/-- Each layout position roots to its leaf: the next field root, or a zero node in a gap. -/
private theorem placeSlots_roots : ∀ (active : List Bool) (ps : List (Desc × Value))
    (roots : List Bytes), active.countP id = ps.length →
    ps.mapM (fun p => hashTreeRoot p.1 p.2) = .ok roots →
    ∃ slots, placeSlots active ps = .ok slots ∧
      ∀ f : Option (Desc × Value) → Except Err Bytes, f none = .ok zeroChunk →
        (∀ p ∈ ps, f (some p) = hashTreeRoot p.1 p.2) →
        slots.mapM f = .ok (slotRoots active roots)
  | [], ps, roots, hc, hr => by
    have hps : ps = [] := List.length_eq_zero_iff.mp (by simpa using hc.symm)
    subst hps
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    exact ⟨[], rfl, fun _ _ _ => rfl⟩
  | false :: active, ps, roots, hc, hr => by
    obtain ⟨slots, hp, hm⟩ := placeSlots_roots active ps roots (by simpa using hc) hr
    refine ⟨none :: slots, ?_, fun f hf hs => ?_⟩
    · simp [placeSlots, hp, Pure.pure, Except.pure, Bind.bind, Except.bind]
    · simp [List.mapM_cons, hm f hf hs, hf, slotRoots, Pure.pure, Except.pure, Bind.bind,
        Except.bind]
  | true :: active, [], roots, hc, _ => by simp at hc
  | true :: active, p :: ps, roots, hc, hr => by
    rw [List.mapM_cons] at hr
    cases h1 : hashTreeRoot p.1 p.2 with
    | error e => simp [h1, Bind.bind, Except.bind] at hr
    | ok r =>
      cases h2 : ps.mapM (fun p => hashTreeRoot p.1 p.2) with
      | error e => simp [h1, h2, Bind.bind, Except.bind] at hr
      | ok rs =>
        simp only [h1, h2, Bind.bind, Except.bind, Pure.pure, Except.pure,
          Except.ok.injEq] at hr
        subst hr
        obtain ⟨slots, hp, hm⟩ := placeSlots_roots active ps rs (by simpa using hc) h2
        refine ⟨some p :: slots, ?_, fun f hf hs => ?_⟩
        · simp [placeSlots, hp, Pure.pure, Except.pure, Bind.bind, Except.bind]
        · have hp1 : f (some p) = .ok r := by rw [hs p (by simp), h1]
          simp [List.mapM_cons, hm f hf (fun q hq => hs q (by simp [hq])), hp1, slotRoots,
            Pure.pure, Except.pure, Bind.bind, Except.bind]

/-- **The root of a progressive container** according to EthLib, when each active position has a
field, each field a value, and each value a root: the progressive tree of its leaves, and the
`active_fields` node mixed in on the right. -/
theorem hashTreeRoot_progressiveContainer (active : List Bool) (names : List String)
    (fields : List Desc) (values : List Value) (roots : List Bytes)
    (hlen : fields.length = values.length) (hcount : active.countP id = fields.length)
    (hroots : (fields.zip values).mapM (fun p => hashTreeRoot p.1 p.2) = .ok roots) :
    hashTreeRoot (.progressiveContainer active names fields) (.seq values) =
      (activeFieldsWord active).map
        fun word => mixIn (merkleizeProgressiveUnchecked (slotRoots active roots)) word := by
  rw [hashTreeRoot_eq_nesting, show (Desc.progressiveContainer active names fields).nesting =
    Desc.deepestNesting fields + 1 from rfl, hashTreeRootAt_succ]
  obtain ⟨slots, hp, hm⟩ := placeSlots_roots active (fields.zip values) roots
    (by simp [hcount, hlen]) hroots
  cases hword : activeFieldsWord active with
  | error e =>
    simp [merkleLayout, layoutSlots, hlen, hcount, hp, hword, Except.map, Pure.pure, Except.pure,
      Bind.bind, Except.bind]
  | ok word =>
  have hlay : merkleLayout (.progressiveContainer active names fields) (.seq values) =
      .ok (MerkleLayout.nesting slots none (some word)) := by
    simp [merkleLayout, layoutSlots, hlen, hcount, hp, hword, Pure.pure, Except.pure, Bind.bind,
      Except.bind]
  have hchunks : layoutChunksAt (Desc.deepestNesting fields)
      (MerkleLayout.nesting slots none (some word)) =
      .ok (slotRoots active roots).toArray := by
    simp only [layoutChunksAt_eq, MerkleLayout.nesting, Leaves.count, Option.getD_none,
      List.drop_zero, Nat.sub_zero, List.take_length]
    rw [hm _ rfl (fun ⟨d, v⟩ hdv => hashTreeRootAt_eq_hashTreeRoot _ _ _
      (nesting_le_deepest fields d (List.of_mem_zip hdv).1))]
    rfl
  simp only [hlay, Bind.bind, Except.bind]
  rw [hchunks]
  rfl

/-! ## The example containers -/

def psfActive : List Bool := [true]
def psfNames : List String := ["a"]
def psfFields : List Desc := [Desc.uint8]

def pslActive : List Bool := [false, false, false, false, true]
def pslNames : List String := ["c"]
def pslFields : List Desc := [.progressiveBitList none]

def epbActive : List Bool := List.replicate 12 true
def epbNames : List String :=
  ["parent_block_hash", "parent_block_root", "block_hash", "prev_randao", "fee_recipient",
    "gas_limit", "builder_index", "slot", "value", "execution_payment", "blob_kzg_commitments",
    "execution_requests_root"]
def epbFields : List Desc :=
  [.byteVector 32, .byteVector 32, .byteVector 32, .byteVector 32, .byteVector 20, Desc.uint64,
    Desc.uint64, Desc.uint64, Desc.uint64, Desc.uint64,
    .progressiveList (.byteVector 48) (some 4096), .byteVector 32]

/-- The descriptor above is EthLib's own for the bid (mainnet), at the EthLib commit pinned in
`lake-manifest.json`, in both forks that have one: 12 fields, with `blob_kzg_commitments` as a
progressive list of at most 4096 vectors of 48 bytes. -/
theorem epb_desc :
    SszType.desc (EthLib.Consensus.ExecutionPayloadBid EthLib.Consensus.Preset.mainnet
      .glamsterdam) = .progressiveContainer epbActive epbNames epbFields ∧
    SszType.desc (EthLib.Consensus.ExecutionPayloadBid EthLib.Consensus.Preset.mainnet
      .hegota) = .progressiveContainer epbActive epbNames epbFields :=
  ⟨rfl, rfl⟩

def epbV (x : libssz_types.verif_example.ExecutionPayloadBid) : Value :=
  .seq [.bytes (bytes x.parent_block_hash.val), .bytes (bytes x.parent_block_root.val),
    .bytes (bytes x.block_hash.val), .bytes (bytes x.prev_randao.val),
    .bytes (bytes x.fee_recipient.val), .uint x.gas_limit.val, .uint x.builder_index.val,
    .uint x.slot.val, .uint x.value.val, .uint x.execution_payment.val,
    .seq (x.blob_kzg_commitments.val.map fun a => .bytes (bytes a.val)),
    .bytes (bytes x.execution_requests_root.val)]

section Roots

variable {H : Type} (inst : libssz_merkle.Sha256Hasher H) (h : H) (hl : Lawful inst h)

include hl in
/-- **`ProgressiveSingleField`**: the `hash_tree_root` that the macro generates is EthLib's. -/
theorem ProgressiveSingleField.hash_tree_root.spec
    (x : libssz_types.verif_example.ProgressiveSingleField) :
    libssz_types.verif_example.ProgressiveSingleField.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      inst x h ⦃ r =>
      hashTreeRoot (.progressiveContainer psfActive psfNames psfFields) (.seq [.uint x.a.val]) =
        .ok (bytes r.val) ⦄ := by
  unfold libssz_types.verif_example.ProgressiveSingleField.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
  step with U8.hash_tree_root.spec inst h x.a as ⟨ a0, h0 ⟩
  simp only [lift, bind_ok]
  step with merkleize_progressive.spec inst h hl
    (Array.make 1#usize [a0] (by simp)).to_slice (by simp [Array.to_slice]; scalar_tac)
    as ⟨ r0, hr0 ⟩
  step with hash_nodes.spec inst h hl r0 _ as ⟨ r, hr ⟩
  rw [hashTreeRoot_progressiveContainer psfActive psfNames psfFields _ [bytes a0.val] rfl rfl
    (by simp [psfFields, h0, Pure.pure, Except.pure, Bind.bind, Except.bind]), hr, hr0,
    ← mixIn_eq]
  have hc : chunksOf (Array.make 1#usize [a0] (by simp)).to_slice.val = #[bytes a0.val] := by
    simp [chunksOf, Array.to_slice]
  have hw : activeFieldsWord psfActive = .ok (bytes
      libssz_types.verif_example.HashTreeRootProgressiveSingleField.hash_tree_root.ACTIVE_FIELDS.val) := by
    unfold libssz_types.verif_example.HashTreeRootProgressiveSingleField.hash_tree_root.ACTIVE_FIELDS
    rfl
  rw [hc, hw]
  rfl

include hl in
/-- **`ProgressiveSingleList`** (four gaps, then a progressive bitlist): the `hash_tree_root`
that the macro generates is EthLib's, if the bitlist's bytes are canonical. -/
theorem ProgressiveSingleList.hash_tree_root.spec
    (x : libssz_types.verif_example.ProgressiveSingleList)
    (hc : Canon (bytes x.c.bytes.val) x.c.len.val) :
    libssz_types.verif_example.ProgressiveSingleList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      inst x h ⦃ r =>
      hashTreeRoot (.progressiveContainer pslActive pslNames pslFields)
        (.seq [.bits (unpackBits (bytes x.c.bytes.val) x.c.len.val)]) = .ok (bytes r.val) ⦄ := by
  unfold libssz_types.verif_example.ProgressiveSingleList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
  step with ProgressiveBitlist.hash_tree_root.spec inst h hl x.c hc as ⟨ a4, h4 ⟩
  simp only [lift, bind_ok]
  step with merkleize_progressive.spec inst h hl
    (Array.make 5#usize [zeroNode, zeroNode, zeroNode, zeroNode, a4] (by simp)).to_slice
    (by simp [Array.to_slice]; scalar_tac) as ⟨ r0, hr0 ⟩
  step with hash_nodes.spec inst h hl r0 _ as ⟨ r, hr ⟩
  rw [hashTreeRoot_progressiveContainer pslActive pslNames pslFields _ [bytes a4.val] rfl rfl
    (by simp [pslFields, h4, Pure.pure, Except.pure, Bind.bind, Except.bind]), hr, hr0,
    ← mixIn_eq]
  have hc : chunksOf (Array.make 5#usize [zeroNode, zeroNode, zeroNode, zeroNode, a4]
      (by simp)).to_slice.val = #[bytes zeroNode.val, bytes zeroNode.val, bytes zeroNode.val,
        bytes zeroNode.val, bytes a4.val] := by
    simp [chunksOf, Array.to_slice]
  have hw : activeFieldsWord pslActive = .ok (bytes
      libssz_types.verif_example.HashTreeRootProgressiveSingleList.hash_tree_root.ACTIVE_FIELDS.val) := by
    unfold libssz_types.verif_example.HashTreeRootProgressiveSingleList.hash_tree_root.ACTIVE_FIELDS
    rfl
  rw [hc, bytes_zeroNode, hw]
  rfl

include hl in
/-- **`LimitedProgressiveList<[u8; M], N>`**: the `hash_tree_root` is EthLib's for a
`ProgressiveList[ByteVector[M]]` with the limit `N`, if the list keeps that limit. It requires
that `12` times the length fits in a `usize`, as `ProgressiveList` does. -/
theorem LimitedProgressiveListU8N.hash_tree_root.spec {M N : Std.Usize}
    (l : libssz_types.verif_example.LimitedProgressiveList (Std.Array Std.U8 M) N)
    (hN : l.length ≤ N.val) (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.verif_example.LimitedProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      (libssz_types.ArrayU8N.Insts.Libssz_merkleHashTreeRoot M)
      (libssz_types.ArrayU8N.Insts.LibsszEncodeSszEncode M) inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.byteVector M.val) (some N.val))
        (.seq (l.val.map fun a => .bytes (bytes a.val))) = .ok (bytes r.val) ⦄ := by
  unfold
    libssz_types.verif_example.LimitedProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
  rw [hashTreeRoot_progressiveList_limit _ _ _ (by simpa using hN)]
  exact ProgressiveListU8N.hash_tree_root.spec inst h hl l hcap

include hl in
/-- **`ExecutionPayloadBid`** (gloas): the `hash_tree_root` that the macro generates is EthLib's,
if the bid has at most 4096 KZG commitments, the limit of their list. -/
theorem ExecutionPayloadBid.hash_tree_root.spec
    (x : libssz_types.verif_example.ExecutionPayloadBid)
    (hk : x.blob_kzg_commitments.length ≤ 4096) :
    libssz_types.verif_example.ExecutionPayloadBid.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      inst x h ⦃ r =>
      hashTreeRoot (.progressiveContainer epbActive epbNames epbFields) (epbV x) =
        .ok (bytes r.val) ⦄ := by
  have hcap : 12 * x.blob_kzg_commitments.length ≤ Usize.max := by
    have : 2 ^ 32 - 1 ≤ Usize.max := usize_max_ge
    omega
  unfold libssz_types.verif_example.ExecutionPayloadBid.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
  step with ArrayU8N.hash_tree_root.spec inst h hl x.parent_block_hash as ⟨ a0, h0 ⟩
  step with ArrayU8N.hash_tree_root.spec inst h hl x.parent_block_root as ⟨ a1, h1 ⟩
  step with ArrayU8N.hash_tree_root.spec inst h hl x.block_hash as ⟨ a2, h2 ⟩
  step with ArrayU8N.hash_tree_root.spec inst h hl x.prev_randao as ⟨ a3, h3 ⟩
  step with ArrayU8N.hash_tree_root.spec inst h hl x.fee_recipient as ⟨ a4, h4 ⟩
  step with U64.hash_tree_root.spec inst h x.gas_limit as ⟨ a5, h5 ⟩
  step with U64.hash_tree_root.spec inst h x.builder_index as ⟨ a6, h6 ⟩
  step with U64.hash_tree_root.spec inst h x.slot as ⟨ a7, h7 ⟩
  step with U64.hash_tree_root.spec inst h x.value as ⟨ a8, h8 ⟩
  step with U64.hash_tree_root.spec inst h x.execution_payment as ⟨ a9, h9 ⟩
  step with LimitedProgressiveListU8N.hash_tree_root.spec inst h hl x.blob_kzg_commitments hk hcap
    as ⟨ a10, h10 ⟩
  step with ArrayU8N.hash_tree_root.spec inst h hl x.execution_requests_root as ⟨ a11, h11 ⟩
  simp only [lift, bind_ok]
  step with merkleize_progressive.spec inst h hl
    (Array.make 12#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
      (by simp)).to_slice (by simp [Array.to_slice]; scalar_tac) as ⟨ r0, hr0 ⟩
  step with hash_nodes.spec inst h hl r0 _ as ⟨ r, hr ⟩
  unfold epbV
  rw [hashTreeRoot_progressiveContainer epbActive epbNames epbFields _
    [bytes a0.val, bytes a1.val, bytes a2.val, bytes a3.val, bytes a4.val, bytes a5.val,
      bytes a6.val, bytes a7.val, bytes a8.val, bytes a9.val, bytes a10.val, bytes a11.val]
    rfl rfl
    (by
      simp only [epbFields] at *
      simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Pure.pure, Except.pure,
        Bind.bind, Except.bind]), hr, hr0, ← mixIn_eq]
  have hc : chunksOf (Array.make 12#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
      (by simp)).to_slice.val =
      #[bytes a0.val, bytes a1.val, bytes a2.val, bytes a3.val, bytes a4.val, bytes a5.val,
        bytes a6.val, bytes a7.val, bytes a8.val, bytes a9.val, bytes a10.val,
        bytes a11.val] := by
    simp [chunksOf, Array.to_slice]
  have hw : activeFieldsWord epbActive = .ok (bytes
      libssz_types.verif_example.HashTreeRootExecutionPayloadBid.hash_tree_root.ACTIVE_FIELDS.val) := by
    unfold libssz_types.verif_example.HashTreeRootExecutionPayloadBid.hash_tree_root.ACTIVE_FIELDS
    rfl
  rw [hc, hw]
  rfl

end Roots

end Libssz.SszTypes
