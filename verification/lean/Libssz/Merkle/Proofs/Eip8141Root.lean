module
public import Libssz.Merkle.Proofs.Pack40
@[expose] public section

/-!
# EIP-8141 Frame Transaction and Receipt: SSZ Descriptors and 40-Byte Root Refinement

Defines the exact EIP-8141 SSZ descriptors (matching EIP-7495, EIP-7916, and EIP-8016),
projects the Aeneas-extracted Rust types into `EthLib.Serialization.Ssz.Value`, and proves that
the extracted Rust 40-byte Merkleizers (`transaction_root_40` and `receipt_root_40`) refine
`EthLib.Serialization.Ssz.hashTreeRoot40` for every `Lawful40` hasher and both packing modes.
-/

open Aeneas Aeneas.Std Result
open libssz_merkle
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Merkle.Eip8141

/-! ## EthLib SSZ Descriptors for EIP-8141 -/

def executionAddressDesc : Desc := .byteVector 20
def bytes32Desc : Desc := .byteVector 32
def progressiveByteListDesc : Desc := .progressiveList (.uint 1) none

def frameGasAmountsDesc : Desc :=
  .progressiveContainer [true, true] ["execution", "state"] [.uint 8, .uint 8]

def basicFrameDesc : Desc :=
  .progressiveContainer (List.replicate 6 true)
    ["mode", "flags", "target", "limits", "value", "data"]
    [.uint 1, .uint 1, executionAddressDesc, frameGasAmountsDesc, .uint 32, progressiveByteListDesc]

def frameDesc : Desc :=
  .compatibleUnion [1] [basicFrameDesc]

def frameTxFeesDesc : Desc :=
  .progressiveContainer [true, true]
    ["max_fee", "max_priority_fee_per_gas"]
    [.uint 32, .uint 32]

def basicFrameTxPayloadDesc : Desc :=
  .progressiveContainer (List.replicate 7 true)
    ["chain_id", "nonce_keys", "nonce", "sender", "frames", "fees", "blob_versioned_hashes"]
    [ .uint 32,
      .progressiveList (.uint 32) none,
      .uint 8,
      executionAddressDesc,
      .progressiveList frameDesc none,
      frameTxFeesDesc,
      .progressiveList bytes32Desc none ]

def transactionPayloadDesc : Desc :=
  .compatibleUnion [1] [basicFrameTxPayloadDesc]

def transactionDesc : Desc :=
  .container ["payload", "proofs"]
    [transactionPayloadDesc, .progressiveList progressiveByteListDesc none]

def logDesc : Desc :=
  .container ["address", "topics", "data"]
    [executionAddressDesc, .list bytes32Desc 4, progressiveByteListDesc]

def basicFrameReceiptDesc : Desc :=
  .progressiveContainer [true, true, true]
    ["status", "gas_used", "logs"]
    [.uint 1, frameGasAmountsDesc, .progressiveList logDesc none]

def frameReceiptDesc : Desc :=
  .compatibleUnion [1] [basicFrameReceiptDesc]

def frameTxReceiptDesc : Desc :=
  .progressiveContainer [true, true, true]
    ["cumulative_gas_used", "payer", "frame_receipts"]
    [.uint 8, executionAddressDesc, .progressiveList frameReceiptDesc none]

def receiptDesc : Desc :=
  .compatibleUnion [1] [frameTxReceiptDesc]

theorem transactionDesc_wellFormed : transactionDesc.wellFormed = .ok () := rfl
theorem receiptDesc_wellFormed : receiptDesc.wellFormed = .ok () := rfl

/-! ## Projections from Rust structs to EthLib `Value` -/

def uint256ToValue (u : merkle40.Uint256) : Value :=
  .uint (readUint (bytes u.val) 0 32)

def byteListToValue (v : alloc.vec.Vec Std.U8) : Value :=
  .seq (v.val.map fun b => .uint b.val)

def frameGasAmountsToValue (g : eip8141.FrameGasAmounts) : Value :=
  .seq [.uint g.execution.val, .uint g.state.val]

def basicFrameToValue (f : eip8141.BasicFrame) : Value :=
  .seq [
    .uint f.mode.val,
    .uint f.flags.val,
    .bytes (bytes f.target.val),
    frameGasAmountsToValue f.limits,
    uint256ToValue f.value,
    byteListToValue f.data
  ]

def frameToValue : eip8141.Frame → Value
  | .Basic inner => .union 1 (basicFrameToValue inner)

def frameTxFeesToValue (f : eip8141.FrameTxFees) : Value :=
  .seq [uint256ToValue f.max_fee, uint256ToValue f.max_priority_fee_per_gas]

def basicTxPayloadToValue (p : eip8141.BasicFrameTransactionPayload) : Value :=
  .seq [
    uint256ToValue p.chain_id,
    .seq (p.nonce_keys.val.map uint256ToValue),
    .uint p.nonce.val,
    .bytes (bytes p.sender.val),
    .seq (p.frames.val.map frameToValue),
    frameTxFeesToValue p.fees,
    .seq (p.blob_versioned_hashes.val.map fun h => .bytes (bytes h.val))
  ]

def txPayloadToValue : eip8141.TransactionPayload → Value
  | .Basic inner => .union 1 (basicTxPayloadToValue inner)

def transactionToValue (tx : eip8141.Transaction) : Value :=
  .seq [txPayloadToValue tx.payload, .seq (tx.proofs.val.map byteListToValue)]

def logToValue (l : eip8141.Log) : Value :=
  .seq [
    .bytes (bytes l.address.val),
    .seq (l.topics.val.map fun t => .bytes (bytes t.val)),
    byteListToValue l.data
  ]

def basicFrameReceiptToValue (r : eip8141.BasicFrameReceipt) : Value :=
  .seq [
    .uint r.status.val,
    frameGasAmountsToValue r.gas_used,
    .seq (r.logs.val.map logToValue)
  ]

def frameReceiptToValue : eip8141.FrameReceipt → Value
  | .Basic inner => .union 1 (basicFrameReceiptToValue inner)

def frameTxReceiptToValue (r : eip8141.FrameTransactionReceipt) : Value :=
  .seq [
    .uint r.cumulative_gas_used.val,
    .bytes (bytes r.payer.val),
    .seq (r.frame_receipts.val.map frameReceiptToValue)
  ]

def receiptToValue : eip8141.Receipt → Value
  | .FrameTx inner => .union 1 (frameTxReceiptToValue inner)

/-! ## Boundedness invariants (established by canonical decoding from `< 2^32`-byte inputs) -/

def BasicFrameBounded (f : eip8141.BasicFrame) : Prop :=
  f.data.val.length < 2 ^ 32

def FrameBounded : eip8141.Frame → Prop
  | .Basic inner => BasicFrameBounded inner

def BasicTxPayloadBounded (p : eip8141.BasicFrameTransactionPayload) : Prop :=
  p.nonce_keys.val.length * 32 < 2 ^ 32 ∧
  p.frames.val.length < 2 ^ 30 ∧
  (∀ f ∈ p.frames.val, FrameBounded f) ∧
  p.blob_versioned_hashes.val.length < 2 ^ 30

def TxPayloadBounded : eip8141.TransactionPayload → Prop
  | .Basic inner => BasicTxPayloadBounded inner

def TransactionBounded (tx : eip8141.Transaction) : Prop :=
  TxPayloadBounded tx.payload ∧
  tx.proofs.val.length < 2 ^ 30 ∧
  (∀ pr ∈ tx.proofs.val, pr.val.length < 2 ^ 32)

def LogBounded (l : eip8141.Log) : Prop :=
  l.topics.val.length ≤ 4 ∧ l.data.val.length < 2 ^ 32

def BasicFrameReceiptBounded (r : eip8141.BasicFrameReceipt) : Prop :=
  r.logs.val.length < 2 ^ 30 ∧ ∀ l ∈ r.logs.val, LogBounded l

def FrameReceiptBounded : eip8141.FrameReceipt → Prop
  | .Basic inner => BasicFrameReceiptBounded inner

def FrameTxReceiptBounded (r : eip8141.FrameTransactionReceipt) : Prop :=
  r.frame_receipts.val.length < 2 ^ 30 ∧ ∀ fr ∈ r.frame_receipts.val, FrameReceiptBounded fr

def ReceiptBounded : eip8141.Receipt → Prop
  | .FrameTx inner => FrameTxReceiptBounded inner

/-! ## Helper: lifting `hashTreeRoot40` to any sufficient budget -/

private theorem merkleLayout_of_merkleLayout40_nested {mode : PackingMode}
    {shape : Desc} {value : Value} {slots : List (Option (Desc × Value))}
    {lim : Option Nat} {mx : Option Bytes}
    (h40 : merkleLayout40 mode shape value = .ok ⟨.nested slots, lim, mx⟩) :
    ∃ mx32, merkleLayout shape value = .ok ⟨.nested slots, lim, mx32⟩ ∧
      mx = mx32.map lift40 := by
  cases shape with
  | bool =>
    unfold merkleLayout40 fixedLeaf40 at h40
    cases hs : serialize .bool value <;> simp [hs, MerkleLayout.packing] at h40
  | uint w =>
    unfold merkleLayout40 fixedLeaf40 at h40
    cases hs : serialize (.uint w) value <;> simp [hs, MerkleLayout.packing] at h40
  | byteVector len =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    split at h40 <;> simp [MerkleLayout.packing] at h40
  | byteList lim' =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    split at h40 <;> simp [MerkleLayout.packing] at h40
  | bitVector len =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    split at h40 <;> simp [MerkleLayout.packing] at h40
  | bitList lim' =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    split at h40 <;> simp [MerkleLayout.packing] at h40
  | progressiveBitList lim' =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    rename_i bs
    cases hb : boundCheck lim' bs.size <;> simp [hb, MerkleLayout.packing] at h40
  | vector elem len =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    rename_i elems
    split at h40
    · cases h40
    · rename_i hlen
      unfold sequenceLayout40 at h40
      split at h40
      · cases hse : serializeEach elem elems <;> simp [hse, MerkleLayout.packing] at h40
      · rename_i hnb
        simp only [MerkleLayout.nesting, Except.ok.injEq, MerkleLayout.mk.injEq,
          Leaves.nested.injEq] at h40
        obtain ⟨rfl, rfl, rfl⟩ := h40
        refine ⟨none, ?_, rfl⟩
        simp [merkleLayout, sequenceLayout, hlen, hnb, MerkleLayout.nesting, pure, Except.pure]
  | list elem lim' =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    rename_i elems
    split at h40
    · cases h40
    · rename_i hlen
      unfold sequenceLayout40 at h40
      split at h40
      · cases hse : serializeEach elem elems <;> simp [hse, MerkleLayout.packing] at h40
      · rename_i hnb
        simp only [MerkleLayout.nesting, Except.ok.injEq, MerkleLayout.mk.injEq,
          Leaves.nested.injEq] at h40
        obtain ⟨rfl, rfl, rfl⟩ := h40
        refine ⟨some (lengthWord elems.length), ?_, rfl⟩
        simp [merkleLayout, sequenceLayout, hlen, hnb, MerkleLayout.nesting, pure, Except.pure]
  | progressiveList elem lim' =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    rename_i elems
    cases hb : boundCheck lim' elems.length with
    | error e => simp [hb] at h40
    | ok _ =>
      simp only [hb] at h40
      unfold sequenceLayout40 at h40
      split at h40
      · cases hse : serializeEach elem elems <;> simp [hse, MerkleLayout.packing] at h40
      · rename_i hnb
        simp only [MerkleLayout.nesting, Except.ok.injEq, MerkleLayout.mk.injEq,
          Leaves.nested.injEq] at h40
        obtain ⟨rfl, rfl, rfl⟩ := h40
        refine ⟨some (lengthWord elems.length), ?_, rfl⟩
        simp [merkleLayout, sequenceLayout, hb, hnb, MerkleLayout.nesting, Bind.bind, Except.bind, pure, Except.pure]
  | container names fields =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    rename_i vals
    split at h40
    · cases h40
    · rename_i hlen
      simp only [MerkleLayout.nesting, Except.ok.injEq, MerkleLayout.mk.injEq,
        Leaves.nested.injEq] at h40
      obtain ⟨rfl, rfl, rfl⟩ := h40
      refine ⟨none, ?_, rfl⟩
      simp [merkleLayout, hlen, MerkleLayout.nesting, pure, Except.pure]
  | progressiveContainer active names fields =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    rename_i vals
    cases hsl : layoutSlots active fields vals with
    | error e => simp [hsl] at h40
    | ok s =>
      simp only [hsl, MerkleLayout.nesting, Except.ok.injEq, MerkleLayout.mk.injEq,
        Leaves.nested.injEq] at h40
      obtain ⟨rfl, rfl, rfl⟩ := h40
      refine ⟨some (activeFieldsWord active), ?_, rfl⟩
      simp [merkleLayout, hsl, MerkleLayout.nesting, Bind.bind, Except.bind, pure, Except.pure]
  | compatibleUnion selectors options =>
    cases value <;> simp only [merkleLayout40] at h40
    all_goals try cases h40
    rename_i sel data
    cases hlu : lookupOption selectors options sel with
    | error e => simp [hlu] at h40
    | ok chosen =>
      simp only [hlu, selectorWord40] at h40
      cases hcs : checkSelector sel with
      | error e => simp [hcs] at h40
      | ok _ =>
        simp only [hcs, MerkleLayout.nesting, Except.ok.injEq, MerkleLayout.mk.injEq,
          Leaves.nested.injEq] at h40
        obtain ⟨rfl, rfl, rfl⟩ := h40
        refine ⟨some (lengthWord sel), ?_, rfl⟩
        simp [merkleLayout, hlu, selectorWord, hcs, MerkleLayout.nesting,
          Bind.bind, Except.bind, pure, Except.pure]

private theorem merkleLayout40_child_nesting (mode : PackingMode) (shape : Desc) (value : Value)
    (layout : MerkleLayout) (slots : List (Option (Desc × Value)))
    (hlay : merkleLayout40 mode shape value = .ok layout)
    (hlv : layout.leaves = .nested slots)
    (s : Desc) (v : Value) (hmem : some (s, v) ∈ slots) :
    s.nesting < shape.nesting := by
  have hlay' : merkleLayout40 mode shape value =
      .ok ⟨.nested slots, layout.limit, layout.mixin⟩ := by
    cases layout; cases hlv; exact hlay
  obtain ⟨_, h32, _⟩ := merkleLayout_of_merkleLayout40_nested hlay'
  exact merkleLayout_child_nesting shape value _ h32 slots rfl s v hmem

private theorem hashTreeRoot40At_budget_mono (mode : PackingMode) (hash : ByteArray → ByteArray)
    (b1 b2 : Nat) (shape : Desc) (value : Value) (r : Bytes)
    (hle : shape.nesting ≤ b1) (h12 : b1 ≤ b2)
    (hr : hashTreeRoot40At mode hash b1 shape value = .ok r) :
    hashTreeRoot40At mode hash b2 shape value = .ok r := by
  induction b1 generalizing b2 shape value r with
  | zero =>
    have hpos : 0 < shape.nesting := by cases shape <;> simp [Desc.nesting]
    omega
  | succ n ih =>
    cases b2 with
    | zero => omega
    | succ m =>
      unfold hashTreeRoot40At at hr ⊢
      cases hlay : merkleLayout40 mode shape value with
      | error e => rw [hlay] at hr; cases hr
      | ok layout =>
        rw [hlay] at hr
        dsimp only at hr ⊢
        cases hch : layoutChunks40At mode hash n layout with
        | error e => rw [hch] at hr; cases hr
        | ok chunks =>
          have hch2 : layoutChunks40At mode hash m layout = .ok chunks := by
            unfold layoutChunks40At at hch ⊢
            cases hlv : layout.leaves with
            | packed cs => simpa [hlv] using hch
            | nested slots =>
              simp only [hlv] at hch ⊢
              cases hmp : slots.mapM (m := Except Err) (fun slot => match slot with
                  | none => .ok zeroNode40
                  | some (s, v) => hashTreeRoot40At mode hash n s v) with
              | error e => erw [hmp] at hch; cases hch
              | ok rs =>
                erw [hmp] at hch
                have hmp2 : slots.mapM (m := Except Err) (fun slot => match slot with
                    | none => .ok zeroNode40
                    | some (s, v) => hashTreeRoot40At mode hash m s v) = .ok rs := by
                  have hchild : ∀ s v, some (s, v) ∈ slots → s.nesting ≤ n := by
                    intro s v hmem
                    have hlt := merkleLayout40_child_nesting mode shape value layout slots hlay hlv s v hmem
                    omega
                  clear hch hlay hlv
                  induction slots generalizing rs with
                  | nil => simp [List.mapM_nil, pure, Except.pure] at hmp ⊢; exact hmp
                  | cons sl rest ihs =>
                    simp only [List.mapM_cons, Bind.bind, Except.bind, pure, Except.pure] at hmp ⊢
                    cases sl with
                    | none =>
                      dsimp only at hmp ⊢
                      cases hrest : rest.mapM (m := Except Err) (fun slot => match slot with
                          | none => .ok zeroNode40
                          | some (s, v) => hashTreeRoot40At mode hash n s v) with
                      | error e => erw [hrest] at hmp; cases hmp
                      | ok rs' =>
                        erw [hrest] at hmp; simp only [Except.ok.injEq] at hmp; subst hmp
                        erw [ihs rs' hrest (fun s v hm => hchild s v (List.mem_cons_of_mem _ hm))]
                    | some sv =>
                      rcases sv with ⟨ s, v ⟩
                      dsimp only at hmp ⊢
                      cases hhd : hashTreeRoot40At mode hash n s v with
                      | error e => rw [hhd] at hmp; cases hmp
                      | ok rhd =>
                        rw [hhd] at hmp; dsimp only at hmp
                        cases hrest : rest.mapM (m := Except Err) (fun slot => match slot with
                            | none => .ok zeroNode40
                            | some (s, v) => hashTreeRoot40At mode hash n s v) with
                        | error e => erw [hrest] at hmp; cases hmp
                        | ok rs' =>
                          erw [hrest] at hmp; simp only [Except.ok.injEq] at hmp; subst hmp
                          have hhd2 := ih m s v rhd (hchild s v (List.mem_cons_self ..)) (by omega) hhd
                          rw [hhd2]; dsimp only
                          erw [ihs rs' hrest (fun s' v' hm => hchild s' v' (List.mem_cons_of_mem _ hm))]
                erw [hmp2]; exact hch
          rw [hch] at hr
          rw [hch2]
          exact hr

private theorem hashTreeRoot40At_of_root (mode : PackingMode) (hash : ByteArray → ByteArray)
    (b : Nat) (shape : Desc) (value : Value) (r : Bytes)
    (hb : shape.nesting ≤ b)
    (hr : hashTreeRoot40 mode hash shape value = .ok r) :
    hashTreeRoot40At mode hash b shape value = .ok r :=
  hashTreeRoot40At_budget_mono mode hash shape.nesting b shape value r (le_refl _) hb hr

private theorem mapM_slots_ok {α : Type} (f : α → Except Err Bytes) (g : α → Bytes)
    (hfg : ∀ x, f x = .ok (g x)) (xs : List α) :
    xs.mapM (m := Except Err) f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, hfg x, Bind.bind, Except.bind, pure, Except.pure, ih, List.map_cons]

/-! ## Root refinement for every EIP-8141 type -/

section Roots

variable {H : Type} (inst : merkle40.MerkleHasher40 H) (h : H)
variable {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h)

include hl in
theorem frame_gas_amounts_root_40.spec (mode : merkle40.PackingMode40)
    (gas : eip8141.FrameGasAmounts) :
    eip8141.frame_gas_amounts_root_40 inst h mode gas ⦃ res =>
      ∃ r, res = .Ok r ∧
        hashTreeRoot40 (PackingMode40.toSpec mode) hash frameGasAmountsDesc
          (frameGasAmountsToValue gas) = .ok (bytes r.val) ⦄ := by
  unfold eip8141.frame_gas_amounts_root_40
  step with U64.hash_tree_root_40.spec (hash := hash) gas.execution mode as ⟨ a, ha ⟩
  step with U64.hash_tree_root_40.spec (hash := hash) gas.state mode as ⟨ a1, ha1 ⟩
  simp only [lift, bind_ok]
  step with merkleize_progressive_40.spec inst h hl
    (Array.to_slice (Array.make 2#usize [a, a1])) (by simp [Array.to_slice, Slice.length]) as ⟨ root, hroot ⟩
  step with mix_in_active_fields_40_all_true hl root 2#usize (by decide) (by decide)
    as ⟨ res, r, h_res_eq, hr ⟩
  subst h_res_eq
  refine ⟨ r, rfl, ?_ ⟩
  have hnest : frameGasAmountsDesc.nesting = 2 := by decide +kernel
  have h1 := hashTreeRoot40At_of_root _ hash 1 (.uint 8) (.uint gas.execution.val) (bytes a.val) (by decide) ha
  have h2 := hashTreeRoot40At_of_root _ hash 1 (.uint 8) (.uint gas.state.val) (bytes a1.val) (by decide) ha1
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  have hlay : merkleLayout40 (PackingMode40.toSpec mode) frameGasAmountsDesc (frameGasAmountsToValue gas) =
      .ok (MerkleLayout.nesting [some (.uint 8, .uint gas.execution.val), some (.uint 8, .uint gas.state.val)]
        none (some (activeFieldsWord40 [true, true]))) := by
    simp [frameGasAmountsDesc, frameGasAmountsToValue, merkleLayout40, layoutSlots, placeSlots, List.replicate]
  rw [hlay]; dsimp only
  have hch : layoutChunks40At (PackingMode40.toSpec mode) hash 1
      (MerkleLayout.nesting [some (.uint 8, .uint gas.execution.val), some (.uint 8, .uint gas.state.val)]
        none (some (activeFieldsWord40 [true, true]))) = .ok #[bytes a.val, bytes a1.val] := by
    simp [layoutChunks40At, MerkleLayout.nesting, executionAddressDesc, uint256ToValue, h1, h2, Bind.bind, Except.bind, pure, Except.pure]
  rw [hch]
  simp [MerkleLayout.nesting]
  have hr' : bytes r.val = mixIn40 hash (bytes root.val) (activeFieldsWord40 [true, true]) := hr
  have hroot' : bytes root.val = merkleizeProgressive40 hash [bytes a.val, bytes a1.val] := by
    simpa [Array.to_slice] using hroot
  rw [hr', hroot']

include hl in
theorem basic_frame_root_40.spec (mode : merkle40.PackingMode40)
    (f : eip8141.BasicFrame) (hb : BasicFrameBounded f) :
    eip8141.basic_frame_root_40 inst h mode f ⦃ res =>
      ∃ r, res = .Ok r ∧
        hashTreeRoot40 (PackingMode40.toSpec mode) hash basicFrameDesc
          (basicFrameToValue f) = .ok (bytes r.val) ⦄ := by
  unfold eip8141.basic_frame_root_40
  step with U8.hash_tree_root_40.spec (hash := hash) f.mode mode as ⟨ a0, ha0 ⟩
  step with U8.hash_tree_root_40.spec (hash := hash) f.flags mode as ⟨ a1, ha1 ⟩
  step with ByteVector.hash_tree_root_40.spec hl f.target mode as ⟨ a2, ha2 ⟩
  step with frame_gas_amounts_root_40.spec inst h hl mode f.limits as ⟨ rlim, a3, h_rlim_eq, ha3 ⟩
  subst h_rlim_eq
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with Uint256.hash_tree_root_40.spec (hash := hash) f.value mode as ⟨ a4, ha4 ⟩
  have hdata_b : (alloc.vec.Vec.deref f.data).length < 2 ^ 32 := by
    simpa [BasicFrameBounded, alloc.vec.Vec.deref, Slice.length] using hb
  step with progressive_byte_list_root_40.spec hl mode (alloc.vec.Vec.deref f.data) hdata_b as ⟨ a5, ha5 ⟩
  simp only [lift, bind_ok]
  step with merkleize_progressive_40.spec inst h hl
    (Array.to_slice (Array.make 6#usize [a0, a1, a2, a3, a4, a5]))
    (by simp [Array.to_slice, Slice.length]) as ⟨ root, hroot ⟩
  step with mix_in_active_fields_40_all_true hl root 6#usize (by decide) (by decide)
    as ⟨ res, r, h_res_eq, hr ⟩
  subst h_res_eq
  refine ⟨ r, rfl, ?_ ⟩
  have hnest : basicFrameDesc.nesting = 3 := by decide +kernel
  have h0' := hashTreeRoot40At_of_root _ hash 2 _ _ _ (by decide) ha0
  have h1' := hashTreeRoot40At_of_root _ hash 2 _ _ _ (by decide) ha1
  have h2' := hashTreeRoot40At_of_root _ hash 2 _ _ _ (by decide) ha2
  have h3' := hashTreeRoot40At_of_root _ hash 2 _ _ _ (by decide +kernel) ha3
  have h4' := hashTreeRoot40At_of_root _ hash 2 _ _ _ (by decide) ha4
  have ha5' : hashTreeRoot40 (PackingMode40.toSpec mode) hash progressiveByteListDesc (byteListToValue f.data) =
      .ok (bytes a5.val) := by
    simpa [progressiveByteListDesc, byteListToValue, alloc.vec.Vec.deref] using ha5
  have h5' := hashTreeRoot40At_of_root _ hash 2 _ _ _ (by decide) ha5'
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  have hlay : merkleLayout40 (PackingMode40.toSpec mode) basicFrameDesc (basicFrameToValue f) =
      .ok (MerkleLayout.nesting
        [some (.uint 1, .uint f.mode.val),
         some (.uint 1, .uint f.flags.val),
         some (executionAddressDesc, .bytes (bytes f.target.val)),
         some (frameGasAmountsDesc, frameGasAmountsToValue f.limits),
         some (.uint 32, uint256ToValue f.value),
         some (progressiveByteListDesc, byteListToValue f.data)]
        none (some (activeFieldsWord40 (List.replicate 6 true)))) := by
    simp [basicFrameDesc, basicFrameToValue, merkleLayout40, layoutSlots, placeSlots, List.replicate]
  rw [hlay]; dsimp only
  have hch : layoutChunks40At (PackingMode40.toSpec mode) hash 2
      (MerkleLayout.nesting
        [some (.uint 1, .uint f.mode.val),
         some (.uint 1, .uint f.flags.val),
         some (executionAddressDesc, .bytes (bytes f.target.val)),
         some (frameGasAmountsDesc, frameGasAmountsToValue f.limits),
         some (.uint 32, uint256ToValue f.value),
         some (progressiveByteListDesc, byteListToValue f.data)]
        none (some (activeFieldsWord40 (List.replicate 6 true)))) =
      .ok #[bytes a0.val, bytes a1.val, bytes a2.val, bytes a3.val, bytes a4.val, bytes a5.val] := by
    simp [layoutChunks40At, MerkleLayout.nesting, executionAddressDesc, uint256ToValue, h0', h1', h2', h3', h4', h5',
      Bind.bind, Except.bind, pure, Except.pure]
  rw [hch]
  simp [MerkleLayout.nesting]
  have hroot' : bytes root.val = merkleizeProgressive40 hash
      [bytes a0.val, bytes a1.val, bytes a2.val, bytes a3.val, bytes a4.val, bytes a5.val] := by
    simpa [Array.to_slice] using hroot
  rw [hr, hroot']; rfl

include hl in
theorem frame_root_40.spec (mode : merkle40.PackingMode40)
    (fr : eip8141.Frame) (hb : FrameBounded fr) :
    eip8141.frame_root_40 inst h mode fr ⦃ res =>
      ∃ r, res = .Ok r ∧
        hashTreeRoot40 (PackingMode40.toSpec mode) hash frameDesc
          (frameToValue fr) = .ok (bytes r.val) ⦄ := by
  cases fr with | Basic inner =>
  unfold eip8141.frame_root_40
  step with basic_frame_root_40.spec inst h hl mode inner hb as ⟨ ri, innerRoot, h_ri_eq, hinner ⟩
  subst h_ri_eq
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with mix_in_selector_40.spec inst h hl innerRoot eip8141.UNION_SELECTOR_BASIC as ⟨ res, hres ⟩
  have hsel1 : eip8141.UNION_SELECTOR_BASIC.val = 1 := by simp [eip8141.UNION_SELECTOR_BASIC]
  have hvalid : ¬ (eip8141.UNION_SELECTOR_BASIC.val = 0 ∨ 127 < eip8141.UNION_SELECTOR_BASIC.val) := by
    rw [hsel1]; decide
  rw [ite_eq_right hvalid] at hres
  rcases hres with ⟨ r, rfl, w, hw, hr ⟩
  refine ⟨ r, rfl, ?_ ⟩
  have hnest : frameDesc.nesting = 4 := by decide +kernel
  have hinner' := hashTreeRoot40At_of_root _ hash 3 _ _ _ (by decide +kernel) hinner
  rw [hsel1] at hw
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  have hlay : merkleLayout40 (PackingMode40.toSpec mode) frameDesc (frameToValue (.Basic inner)) =
      .ok (MerkleLayout.nesting [some (basicFrameDesc, basicFrameToValue inner)] (some 1) (some w)) := by
    simp [frameDesc, frameToValue, merkleLayout40, lookupOption, hw]
  rw [hlay]; dsimp only
  have hch : layoutChunks40At (PackingMode40.toSpec mode) hash 3
      (MerkleLayout.nesting [some (basicFrameDesc, basicFrameToValue inner)] (some 1) (some w)) =
      .ok #[bytes innerRoot.val] := by
    simp [layoutChunks40At, MerkleLayout.nesting, executionAddressDesc, uint256ToValue, hinner', Bind.bind, Except.bind, pure, Except.pure]
  rw [hch]
  simp only [MerkleLayout.nesting, merkleizeBounded40, show ¬ (1 < (#[bytes innerRoot.val] : _root_.Array Bytes).size) by simp,
    ↓reduceIte, depthFor_one, subtreeRoot_zero, padded]
  simp [hr]

include hl in
theorem frame_tx_fees_root_40.spec (mode : merkle40.PackingMode40)
    (fees : eip8141.FrameTxFees) :
    eip8141.frame_tx_fees_root_40 inst h mode fees ⦃ res =>
      ∃ r, res = .Ok r ∧
        hashTreeRoot40 (PackingMode40.toSpec mode) hash frameTxFeesDesc
          (frameTxFeesToValue fees) = .ok (bytes r.val) ⦄ := by
  unfold eip8141.frame_tx_fees_root_40
  step with Uint256.hash_tree_root_40.spec (hash := hash) fees.max_fee mode as ⟨ a, ha ⟩
  step with Uint256.hash_tree_root_40.spec (hash := hash) fees.max_priority_fee_per_gas mode as ⟨ a1, ha1 ⟩
  simp only [lift, bind_ok]
  step with merkleize_progressive_40.spec inst h hl
    (Array.to_slice (Array.make 2#usize [a, a1])) (by simp [Array.to_slice, Slice.length]) as ⟨ root, hroot ⟩
  step with mix_in_active_fields_40_all_true hl root 2#usize (by decide) (by decide)
    as ⟨ res, r, h_res_eq, hr ⟩
  subst h_res_eq
  refine ⟨ r, rfl, ?_ ⟩
  have hnest : frameTxFeesDesc.nesting = 2 := by decide +kernel
  have h1 := hashTreeRoot40At_of_root _ hash 1 _ _ _ (by decide) ha
  have h2 := hashTreeRoot40At_of_root _ hash 1 _ _ _ (by decide) ha1
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  have hlay : merkleLayout40 (PackingMode40.toSpec mode) frameTxFeesDesc (frameTxFeesToValue fees) =
      .ok (MerkleLayout.nesting
        [some (.uint 32, uint256ToValue fees.max_fee),
         some (.uint 32, uint256ToValue fees.max_priority_fee_per_gas)]
        none (some (activeFieldsWord40 [true, true]))) := by
    simp [frameTxFeesDesc, frameTxFeesToValue, merkleLayout40, layoutSlots, placeSlots, List.replicate]
  rw [hlay]; dsimp only
  have hch : layoutChunks40At (PackingMode40.toSpec mode) hash 1
      (MerkleLayout.nesting
        [some (.uint 32, uint256ToValue fees.max_fee),
         some (.uint 32, uint256ToValue fees.max_priority_fee_per_gas)]
        none (some (activeFieldsWord40 [true, true]))) = .ok #[bytes a.val, bytes a1.val] := by
    simp [layoutChunks40At, MerkleLayout.nesting, executionAddressDesc, uint256ToValue, h1, h2, Bind.bind, Except.bind, pure, Except.pure]
  rw [hch]
  simp [MerkleLayout.nesting]
  have hroot' : bytes root.val = merkleizeProgressive40 hash [bytes a.val, bytes a1.val] := by
    simpa [Array.to_slice] using hroot
  rw [hr, hroot']; rfl

include hl in
private theorem basic_tx_payload_frames_loop.spec (mode : merkle40.PackingMode40)
    (v : alloc.vec.Vec eip8141.Frame) (acc : alloc.vec.Vec Node40) (i : Std.Usize)
    (hi : i.val ≤ v.val.length)
    (hb : ∀ f ∈ v.val, FrameBounded f)
    (hacc : acc.val.length = i.val)
    (hinv : ∀ k (hk : k < i.val),
        hashTreeRoot40 (PackingMode40.toSpec mode) hash frameDesc
          (frameToValue (v.val[k]'(by omega))) = .ok (bytes (acc.val[k]'(by omega)).val)) :
    eip8141.basic_tx_payload_root_40_loop inst h mode v acc i none ⦃ res err =>
      err = none ∧ res.val.length = v.val.length ∧
      ∀ k (hk : k < v.val.length) (hk' : k < res.val.length),
        hashTreeRoot40 (PackingMode40.toSpec mode) hash frameDesc
          (frameToValue (v.val[k]'hk)) = .ok (bytes (res.val[k]'hk').val) ⦄ := by
  unfold eip8141.basic_tx_payload_root_40_loop
  dsimp only
  spec_split
  · rename_i hlt
    have hi_lt : i.val < v.val.length := by scalar_tac
    simp [core.option.Option.is_none]
    step as ⟨ f, hf ⟩
    have hfb : FrameBounded f := hb f (by rw [hf]; exact List.getElem_mem hi_lt)
    step with frame_root_40.spec inst h hl mode f hfb as ⟨ rf, r1, h_rf_eq, hr1 ⟩
    subst h_rf_eq
    dsimp only
    have hpush_max : acc.val.length < UScalar.max .Usize := by
      have := v.property; scalar_tac
    step as ⟨ acc1, hacc1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply basic_tx_payload_frames_loop.spec mode v acc1 i1 (by scalar_tac) hb (by rw [hacc1]; simp [hacc, hi1])
    intro k hk
    by_cases hki : k < i.val
    · have hget : ∀ h, acc1.val[k]'h = acc.val[k]'(by omega) := fun h => by
        have hq : acc1.val[k]? = acc.val[k]? := by
          rw [hacc1, List.getElem?_append_left (by omega)]
        rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by omega)] at hq
        exact Option.some.inj hq
      rw [hget]; exact hinv k hki
    · have hkeq : k = i.val := by omega
      subst hkeq
      have hget : ∀ h, acc1.val[i.val]'h = r1 := fun h => by
        have hq : acc1.val[i.val]? = some r1 := by
          rw [hacc1, List.getElem?_append_right (by omega)]
          simp [hacc]
        rw [List.getElem?_eq_getElem h] at hq
        exact Option.some.inj hq
      rw [hget, ← hf]; exact hr1
  · simp only [WP.spec_ok]
    have hdone : i.val = v.val.length := by scalar_tac
    refine ⟨ rfl, by omega, fun k hk _ => ?_ ⟩
    exact hinv k (by omega)
termination_by v.val.length - i.val
decreasing_by scalar_decr_tac

include hl in
theorem basic_tx_payload_root_40.spec (mode : merkle40.PackingMode40)
    (p : eip8141.BasicFrameTransactionPayload) (hb : BasicTxPayloadBounded p) :
    eip8141.basic_tx_payload_root_40 inst h mode p ⦃ res =>
      ∃ r, res = .Ok r ∧
        hashTreeRoot40 (PackingMode40.toSpec mode) hash basicFrameTxPayloadDesc
          (basicTxPayloadToValue p) = .ok (bytes r.val) ⦄ := by
  rcases hb with ⟨ hnk, hflen, hfeach, hblen ⟩
  unfold eip8141.basic_tx_payload_root_40
  step with basic_tx_payload_frames_loop.spec inst h hl mode p.frames
    (alloc.vec.Vec.with_capacity Node40 (alloc.vec.Vec.len p.frames)) 0#usize
    (by scalar_tac) hfeach (by simp [alloc.vec.Vec.with_capacity]) (fun k hk => by scalar_tac)
    as ⟨ frame_roots1, err, herr, hfr_len, hfr_each ⟩
  subst herr
  have hfr_b : (alloc.vec.Vec.deref frame_roots1).length < 2 ^ 30 := by
    simp [alloc.vec.Vec.deref, Slice.length]; omega
  step with merkleize_progressive_40.spec inst h hl (alloc.vec.Vec.deref frame_roots1) hfr_b
    as ⟨ frames_tree, hft ⟩
  step with mix_in_length_40.spec inst h hl frames_tree (alloc.vec.Vec.len p.frames)
    as ⟨ frames_root, hfr ⟩
  step with Uint256.hash_tree_root_40.spec (hash := hash) p.chain_id mode as ⟨ a0, ha0 ⟩
  have hnk' : (alloc.vec.Vec.deref p.nonce_keys).length * 32 < 2 ^ 32 := by
    simpa [alloc.vec.Vec.deref, Slice.length] using hnk
  step with progressive_uint256_list_root_40.spec hl mode (alloc.vec.Vec.deref p.nonce_keys) hnk'
    as ⟨ a1, ha1 ⟩
  step with U64.hash_tree_root_40.spec (hash := hash) p.nonce mode as ⟨ a2, ha2 ⟩
  step with ByteVector.hash_tree_root_40.spec hl p.sender mode as ⟨ a3, ha3 ⟩
  step with frame_tx_fees_root_40.spec inst h hl mode p.fees as ⟨ rfee, a5, h_rfee_eq, ha5 ⟩
  subst h_rfee_eq
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hblen' : (alloc.vec.Vec.deref p.blob_versioned_hashes).length < 2 ^ 30 := by
    simpa [BasicFrameBounded, alloc.vec.Vec.deref, Slice.length] using hblen
  step with progressive_bytes32_list_root_40.spec hl (PackingMode40.toSpec mode)
    (alloc.vec.Vec.deref p.blob_versioned_hashes) hblen' as ⟨ a6, ha6 ⟩
  simp only [lift, bind_ok]
  step with merkleize_progressive_40.spec inst h hl
    (Array.to_slice (Array.make 7#usize [a0, a1, a2, a3, frames_root, a5, a6]))
    (by simp [Array.to_slice, Slice.length]) as ⟨ root, hroot ⟩
  step with mix_in_active_fields_40_all_true hl root 7#usize (by decide) (by decide)
    as ⟨ res, r, h_res_eq, hr ⟩
  subst h_res_eq
  refine ⟨ r, rfl, ?_ ⟩
  -- Show `frames_root` equals `hashTreeRoot40 ... (.progressiveList frameDesc none) ...`
  have hframes_spec : hashTreeRoot40 (PackingMode40.toSpec mode) hash
      (.progressiveList frameDesc none) (.seq (p.frames.val.map frameToValue)) =
      .ok (bytes frames_root.val) := by
    have hfn : (Desc.progressiveList frameDesc none).nesting = 5 := by decide +kernel
    have hmapM : (p.frames.val.map fun f => some (frameDesc, frameToValue f)).mapM (m := Except Err)
        (fun slot => match slot with
          | none => .ok zeroNode40
          | some (s, v) => hashTreeRoot40At (PackingMode40.toSpec mode) hash 4 s v) =
        .ok (frame_roots1.val.map fun n => bytes n.val) := by
      have hgen : ∀ (fs : List eip8141.Frame) (ns : List Node40),
          ns.length = fs.length →
          (∀ k (hk : k < fs.length) (hk' : k < ns.length),
            hashTreeRoot40 (PackingMode40.toSpec mode) hash frameDesc
              (frameToValue (fs[k]'hk)) = .ok (bytes (ns[k]'hk').val)) →
          (fs.map fun f => some (frameDesc, frameToValue f)).mapM (m := Except Err)
            (fun slot => match slot with
              | none => .ok zeroNode40
              | some (s, v) => hashTreeRoot40At (PackingMode40.toSpec mode) hash 4 s v) =
            .ok (ns.map fun n => bytes n.val) := by
        intro fs
        induction fs with
        | nil =>
          intro ns hlen _
          cases ns with | nil => rfl | cons _ _ => simp at hlen
        | cons f fs ih =>
          intro ns hlen heach
          cases ns with | nil => simp at hlen | cons n ns =>
          have h0 := hashTreeRoot40At_of_root _ hash 4 frameDesc (frameToValue f) (bytes n.val)
            (by decide +kernel) (heach 0 (by simp) (by simp))
          have htail := ih ns (by simpa using hlen) (fun k hk hk' => heach (k + 1) (by simpa using hk) (by simpa using hk'))
          simp only [List.map_cons, List.mapM_cons, h0, Bind.bind, Except.bind, pure, Except.pure, htail]
      exact hgen p.frames.val frame_roots1.val hfr_len hfr_each
    unfold hashTreeRoot40
    rw [hfn]
    unfold hashTreeRoot40At
    simp only [merkleLayout40, boundCheck, sequenceLayout40, show frameDesc.isBasic = false by decide,
      Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def, List.length_map]
    have hch_f : layoutChunks40At (PackingMode40.toSpec mode) hash 4
        (MerkleLayout.nesting (p.frames.val.map fun f => some (frameDesc, frameToValue f))
          none (some (lengthWord40 p.frames.val.length))) =
        .ok (frame_roots1.val.map fun n => bytes n.val).toArray := by
      unfold layoutChunks40At; simp only [MerkleLayout.nesting]; erw [hmapM]
    rw [hch_f]
    simp [MerkleLayout.nesting]
    have hcd : (alloc.vec.Vec.deref frame_roots1).val = frame_roots1.val := by simp [alloc.vec.Vec.deref]
    have hlen_f : (alloc.vec.Vec.len p.frames).val = p.frames.val.length := rfl
    rw [hfr, hft, hcd, hlen_f]
  have hnest : basicFrameTxPayloadDesc.nesting = 6 := by decide +kernel
  have h0' := hashTreeRoot40At_of_root _ hash 5 _ _ _ (by decide) ha0
  have ha1' : hashTreeRoot40 (PackingMode40.toSpec mode) hash (.progressiveList (.uint 32) none)
      (.seq (p.nonce_keys.val.map uint256ToValue)) = .ok (bytes a1.val) := by
    have hfn_u : uint256ToValue = (fun u => Value.uint (readUint (bytes u.val) 0 32)) := rfl
    rw [hfn_u]; simpa [alloc.vec.Vec.deref] using ha1
  have h1' := hashTreeRoot40At_of_root _ hash 5 _ _ _ (by decide) ha1'
  have h2' := hashTreeRoot40At_of_root _ hash 5 _ _ _ (by decide) ha2
  have h3' := hashTreeRoot40At_of_root _ hash 5 _ _ _ (by decide) ha3
  have h4' := hashTreeRoot40At_of_root _ hash 5 _ _ _ (by decide +kernel) hframes_spec
  have h5' := hashTreeRoot40At_of_root _ hash 5 _ _ _ (by decide +kernel) ha5
  have ha6' : hashTreeRoot40 (PackingMode40.toSpec mode) hash (.progressiveList bytes32Desc none)
      (.seq (p.blob_versioned_hashes.val.map fun b => .bytes (bytes b.val))) = .ok (bytes a6.val) := by
    simpa [bytes32Desc, alloc.vec.Vec.deref] using ha6
  have h6' := hashTreeRoot40At_of_root _ hash 5 _ _ _ (by decide) ha6'
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  have hlay : merkleLayout40 (PackingMode40.toSpec mode) basicFrameTxPayloadDesc (basicTxPayloadToValue p) =
      .ok (MerkleLayout.nesting
        [some (.uint 32, uint256ToValue p.chain_id),
         some (.progressiveList (.uint 32) none, .seq (p.nonce_keys.val.map uint256ToValue)),
         some (.uint 8, .uint p.nonce.val),
         some (executionAddressDesc, .bytes (bytes p.sender.val)),
         some (.progressiveList frameDesc none, .seq (p.frames.val.map frameToValue)),
         some (frameTxFeesDesc, frameTxFeesToValue p.fees),
         some (.progressiveList bytes32Desc none,
           .seq (p.blob_versioned_hashes.val.map fun b => .bytes (bytes b.val)))]
        none (some (activeFieldsWord40 (List.replicate 7 true)))) := by
    simp [basicFrameTxPayloadDesc, basicTxPayloadToValue, merkleLayout40, layoutSlots, placeSlots, List.replicate]
  rw [hlay]; dsimp only
  have hch : layoutChunks40At (PackingMode40.toSpec mode) hash 5
      (MerkleLayout.nesting
        [some (.uint 32, uint256ToValue p.chain_id),
         some (.progressiveList (.uint 32) none, .seq (p.nonce_keys.val.map uint256ToValue)),
         some (.uint 8, .uint p.nonce.val),
         some (executionAddressDesc, .bytes (bytes p.sender.val)),
         some (.progressiveList frameDesc none, .seq (p.frames.val.map frameToValue)),
         some (frameTxFeesDesc, frameTxFeesToValue p.fees),
         some (.progressiveList bytes32Desc none,
           .seq (p.blob_versioned_hashes.val.map fun b => .bytes (bytes b.val)))]
        none (some (activeFieldsWord40 (List.replicate 7 true)))) =
      .ok #[bytes a0.val, bytes a1.val, bytes a2.val, bytes a3.val, bytes frames_root.val,
            bytes a5.val, bytes a6.val] := by
    simp [layoutChunks40At, MerkleLayout.nesting, executionAddressDesc, uint256ToValue, h0', h1', h2', h3', h4', h5', h6',
      Bind.bind, Except.bind, pure, Except.pure]
  rw [hch]
  simp [MerkleLayout.nesting]
  have hroot' : bytes root.val = merkleizeProgressive40 hash
      [bytes a0.val, bytes a1.val, bytes a2.val, bytes a3.val, bytes frames_root.val,
       bytes a5.val, bytes a6.val] := by
    simpa [Array.to_slice] using hroot
  rw [hr, hroot']; rfl

include hl in
theorem transaction_payload_root_40.spec (mode : merkle40.PackingMode40)
    (p : eip8141.TransactionPayload) (hb : TxPayloadBounded p) :
    eip8141.transaction_payload_root_40 inst h mode p ⦃ res =>
      ∃ r, res = .Ok r ∧
        hashTreeRoot40 (PackingMode40.toSpec mode) hash transactionPayloadDesc
          (txPayloadToValue p) = .ok (bytes r.val) ⦄ := by
  cases p with | Basic inner =>
  unfold eip8141.transaction_payload_root_40
  step with basic_tx_payload_root_40.spec inst h hl mode inner hb as ⟨ ri, innerRoot, h_ri_eq, hinner ⟩
  subst h_ri_eq
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with mix_in_selector_40.spec inst h hl innerRoot eip8141.UNION_SELECTOR_BASIC as ⟨ res, hres ⟩
  have hsel1 : eip8141.UNION_SELECTOR_BASIC.val = 1 := by simp [eip8141.UNION_SELECTOR_BASIC]
  have hvalid : ¬ (eip8141.UNION_SELECTOR_BASIC.val = 0 ∨ 127 < eip8141.UNION_SELECTOR_BASIC.val) := by
    rw [hsel1]; decide
  rw [ite_eq_right hvalid] at hres
  rcases hres with ⟨ r, rfl, w, hw, hr ⟩
  refine ⟨ r, rfl, ?_ ⟩
  have hnest : transactionPayloadDesc.nesting = 7 := by decide +kernel
  have hinner' := hashTreeRoot40At_of_root _ hash 6 _ _ _ (by decide +kernel) hinner
  rw [hsel1] at hw
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  have hlay : merkleLayout40 (PackingMode40.toSpec mode) transactionPayloadDesc (txPayloadToValue (.Basic inner)) =
      .ok (MerkleLayout.nesting [some (basicFrameTxPayloadDesc, basicTxPayloadToValue inner)] (some 1) (some w)) := by
    simp [transactionPayloadDesc, txPayloadToValue, merkleLayout40, lookupOption, hw]
  rw [hlay]; dsimp only
  have hch : layoutChunks40At (PackingMode40.toSpec mode) hash 6
      (MerkleLayout.nesting [some (basicFrameTxPayloadDesc, basicTxPayloadToValue inner)] (some 1) (some w)) =
      .ok #[bytes innerRoot.val] := by
    simp [layoutChunks40At, MerkleLayout.nesting, executionAddressDesc, uint256ToValue, hinner', Bind.bind, Except.bind, pure, Except.pure]
  rw [hch]
  simp only [MerkleLayout.nesting, merkleizeBounded40, show ¬ (1 < (#[bytes innerRoot.val] : _root_.Array Bytes).size) by simp,
    ↓reduceIte, depthFor_one, subtreeRoot_zero, padded]
  simp [hr]

include hl in
private theorem transaction_proofs_loop.spec (mode : merkle40.PackingMode40)
    (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (acc : alloc.vec.Vec Node40) (i : Std.Usize)
    (hi : i.val ≤ v.val.length)
    (hb : ∀ pr ∈ v.val, pr.val.length < 2 ^ 32)
    (hacc : acc.val.length = i.val)
    (hinv : ∀ k (hk : k < i.val),
        hashTreeRoot40 (PackingMode40.toSpec mode) hash progressiveByteListDesc
          (byteListToValue (v.val[k]'(by omega))) = .ok (bytes (acc.val[k]'(by omega)).val)) :
    eip8141.transaction_root_40_loop inst h mode v acc i ⦃ res =>
      res.val.length = v.val.length ∧
      ∀ k (hk : k < v.val.length) (hk' : k < res.val.length),
        hashTreeRoot40 (PackingMode40.toSpec mode) hash progressiveByteListDesc
          (byteListToValue (v.val[k]'hk)) = .ok (bytes (res.val[k]'hk').val) ⦄ := by
  unfold eip8141.transaction_root_40_loop
  dsimp only
  spec_split
  · rename_i hlt
    have hi_lt : i.val < v.val.length := by scalar_tac
    step as ⟨ pr, hpr ⟩
    have hprb : (alloc.vec.Vec.deref pr).length < 2 ^ 32 := by
      have := hb pr (by rw [hpr]; exact List.getElem_mem hi_lt)
      simpa [alloc.vec.Vec.deref, Slice.length] using this
    step with progressive_byte_list_root_40.spec hl mode (alloc.vec.Vec.deref pr) hprb as ⟨ a, ha ⟩
    have hpush_max : acc.val.length < UScalar.max .Usize := by
      have := v.property; scalar_tac
    step as ⟨ acc1, hacc1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply transaction_proofs_loop.spec mode v acc1 i1 (by scalar_tac) hb (by rw [hacc1]; simp [hacc, hi1])
    intro k hk
    by_cases hki : k < i.val
    · have hget : ∀ h, acc1.val[k]'h = acc.val[k]'(by omega) := fun h => by
        have hq : acc1.val[k]? = acc.val[k]? := by
          rw [hacc1, List.getElem?_append_left (by omega)]
        rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by omega)] at hq
        exact Option.some.inj hq
      rw [hget]; exact hinv k hki
    · have hkeq : k = i.val := by omega
      subst hkeq
      have hget : ∀ h, acc1.val[i.val]'h = a := fun h => by
        have hq : acc1.val[i.val]? = some a := by
          rw [hacc1, List.getElem?_append_right (by omega)]
          simp [hacc]
        rw [List.getElem?_eq_getElem h] at hq
        exact Option.some.inj hq
      rw [hget, ← hpr]
      simpa [progressiveByteListDesc, byteListToValue, alloc.vec.Vec.deref] using ha
  · simp only [WP.spec_ok]
    have hdone : i.val = v.val.length := by scalar_tac
    refine ⟨ by omega, fun k hk _ => hinv k (by omega) ⟩
termination_by v.val.length - i.val
decreasing_by scalar_decr_tac

include hl in
/-- **40-byte root refinement for EIP-8141 `Transaction`.** -/
theorem transaction_root_40.spec (mode : merkle40.PackingMode40)
    (tx : eip8141.Transaction) (hb : TransactionBounded tx) :
    eip8141.transaction_root_40 inst h mode tx ⦃ res =>
      ∃ r, res = .Ok r ∧
        hashTreeRoot40 (PackingMode40.toSpec mode) hash transactionDesc
          (transactionToValue tx) = .ok (bytes r.val) ⦄ := by
  rcases hb with ⟨ hpb, hplen, hpeach ⟩
  unfold eip8141.transaction_root_40
  step with transaction_payload_root_40.spec inst h hl mode tx.payload hpb
    as ⟨ rp, payloadRoot, h_rp_eq, hpay ⟩
  subst h_rp_eq
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with transaction_proofs_loop.spec inst h hl mode tx.proofs
    (alloc.vec.Vec.with_capacity Node40 (alloc.vec.Vec.len tx.proofs)) 0#usize
    (by scalar_tac) hpeach (by simp [alloc.vec.Vec.with_capacity]) (fun k hk => by scalar_tac)
    as ⟨ proof_roots1, hpr_len, hpr_each ⟩
  have hpr_b : (alloc.vec.Vec.deref proof_roots1).length < 2 ^ 30 := by
    simp [alloc.vec.Vec.deref, Slice.length]; omega
  step with merkleize_progressive_40.spec inst h hl (alloc.vec.Vec.deref proof_roots1) hpr_b
    as ⟨ proofs_tree, hpt ⟩
  step with mix_in_length_40.spec inst h hl proofs_tree (alloc.vec.Vec.len tx.proofs)
    as ⟨ proofs_root, hpr ⟩
  simp only [lift, bind_ok]
  step with merkleize_40.spec inst h hl
    (Array.to_slice (Array.make 2#usize [payloadRoot, proofs_root])) (some 2#usize) as ⟨ res, hres ⟩
  have hnot_lt : ¬ ((2#usize).val < (Array.to_slice (Array.make 2#usize [payloadRoot, proofs_root])).length) := by
    simp [Array.to_slice, Slice.length]
  simp at hres
  rcases hres with ⟨ r, rfl, hr ⟩
  refine ⟨ r, rfl, ?_ ⟩
  have hproofs_spec : hashTreeRoot40 (PackingMode40.toSpec mode) hash
      (.progressiveList progressiveByteListDesc none)
      (.seq (tx.proofs.val.map byteListToValue)) = .ok (bytes proofs_root.val) := by
    have hpn : (Desc.progressiveList progressiveByteListDesc none).nesting = 3 := by decide +kernel
    have hmapM : (tx.proofs.val.map fun pr => some (progressiveByteListDesc, byteListToValue pr)).mapM
        (m := Except Err) (fun slot => match slot with
          | none => .ok zeroNode40
          | some (s, v) => hashTreeRoot40At (PackingMode40.toSpec mode) hash 2 s v) =
        .ok (proof_roots1.val.map fun n => bytes n.val) := by
      have hgen : ∀ (ps : List (alloc.vec.Vec Std.U8)) (ns : List Node40),
          ns.length = ps.length →
          (∀ k (hk : k < ps.length) (hk' : k < ns.length),
            hashTreeRoot40 (PackingMode40.toSpec mode) hash progressiveByteListDesc
              (byteListToValue (ps[k]'hk)) = .ok (bytes (ns[k]'hk').val)) →
          (ps.map fun pr => some (progressiveByteListDesc, byteListToValue pr)).mapM (m := Except Err)
            (fun slot => match slot with
              | none => .ok zeroNode40
              | some (s, v) => hashTreeRoot40At (PackingMode40.toSpec mode) hash 2 s v) =
            .ok (ns.map fun n => bytes n.val) := by
        intro ps
        induction ps with
        | nil => intro ns hl _; cases ns with | nil => rfl | cons _ _ => simp at hl
        | cons pr ps ih =>
          intro ns hl heach
          cases ns with | nil => simp at hl | cons n ns =>
          have h0 := hashTreeRoot40At_of_root _ hash 2 progressiveByteListDesc (byteListToValue pr)
            (bytes n.val) (by decide) (heach 0 (by simp) (by simp))
          have htail := ih ns (by simpa using hl) (fun k hk hk' => heach (k + 1) (by simpa using hk) (by simpa using hk'))
          simp only [List.map_cons, List.mapM_cons, h0, Bind.bind, Except.bind, pure, Except.pure, htail]
      exact hgen tx.proofs.val proof_roots1.val hpr_len hpr_each
    unfold hashTreeRoot40
    rw [hpn]
    unfold hashTreeRoot40At
    simp only [merkleLayout40, boundCheck, sequenceLayout40,
      show progressiveByteListDesc.isBasic = false by decide,
      Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def, List.length_map]
    have hch_p : layoutChunks40At (PackingMode40.toSpec mode) hash 2
        (MerkleLayout.nesting (tx.proofs.val.map fun pr => some (progressiveByteListDesc, byteListToValue pr))
          none (some (lengthWord40 tx.proofs.val.length))) =
        .ok (proof_roots1.val.map fun n => bytes n.val).toArray := by
      unfold layoutChunks40At; simp only [MerkleLayout.nesting]; erw [hmapM]
    rw [hch_p]
    simp [MerkleLayout.nesting]
    have hcd : (alloc.vec.Vec.deref proof_roots1).val = proof_roots1.val := by simp [alloc.vec.Vec.deref]
    have hlen_p : (alloc.vec.Vec.len tx.proofs).val = tx.proofs.val.length := rfl
    rw [hpr, hpt, hcd, hlen_p]
  have hnest : transactionDesc.nesting = 8 := by decide +kernel
  have hpay' := hashTreeRoot40At_of_root _ hash 7 _ _ _ (by decide +kernel) hpay
  have hprf' := hashTreeRoot40At_of_root _ hash 7 _ _ _ (by decide +kernel) hproofs_spec
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  have hlay : merkleLayout40 (PackingMode40.toSpec mode) transactionDesc (transactionToValue tx) =
      .ok (MerkleLayout.nesting
        [some (transactionPayloadDesc, txPayloadToValue tx.payload),
         some (.progressiveList progressiveByteListDesc none, .seq (tx.proofs.val.map byteListToValue))]
        (some 2) none) := by
    simp [transactionDesc, transactionToValue, merkleLayout40]
  rw [hlay]; dsimp only
  have hch : layoutChunks40At (PackingMode40.toSpec mode) hash 7
      (MerkleLayout.nesting
        [some (transactionPayloadDesc, txPayloadToValue tx.payload),
         some (.progressiveList progressiveByteListDesc none, .seq (tx.proofs.val.map byteListToValue))]
        (some 2) none) = .ok #[bytes payloadRoot.val, bytes proofs_root.val] := by
    simp [layoutChunks40At, MerkleLayout.nesting, executionAddressDesc, uint256ToValue, hpay', hprf', Bind.bind, Except.bind, pure, Except.pure]
  rw [hch]
  simp only [MerkleLayout.nesting]
  have hr' : merkleizeBounded40 hash #[bytes payloadRoot.val, bytes proofs_root.val] (some 2) =
      .ok (bytes r.val) := by
    simpa [chunksOf40, Array.to_slice] using hr
  rw [hr']

include hl in
theorem log_root_40.spec (mode : merkle40.PackingMode40)
    (l : eip8141.Log) (hb : LogBounded l) :
    eip8141.log_root_40 inst h mode l ⦃ res =>
      ∃ r, res = .Ok r ∧
        hashTreeRoot40 (PackingMode40.toSpec mode) hash logDesc
          (logToValue l) = .ok (bytes r.val) ⦄ := by
  rcases hb with ⟨ htop, hdat ⟩
  unfold eip8141.log_root_40
  step with ByteVector.hash_tree_root_40.spec hl l.address mode as ⟨ a0, ha0 ⟩
  have htop' : (alloc.vec.Vec.deref l.topics).length ≤ eip8141.MAX_TOPICS_PER_LOG.val := by
    simpa [alloc.vec.Vec.deref, Slice.length, eip8141.MAX_TOPICS_PER_LOG] using htop
  step with bounded_bytes32_list_root_40.spec hl (PackingMode40.toSpec mode)
    (alloc.vec.Vec.deref l.topics) eip8141.MAX_TOPICS_PER_LOG htop' as ⟨ rt, a1, h_rt_eq, ha1 ⟩
  subst h_rt_eq
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hdat' : (alloc.vec.Vec.deref l.data).length < 2 ^ 32 := by
    simpa [alloc.vec.Vec.deref, Slice.length] using hdat
  step with progressive_byte_list_root_40.spec hl mode (alloc.vec.Vec.deref l.data) hdat' as ⟨ a2, ha2 ⟩
  simp only [lift, bind_ok]
  step with merkleize_40.spec inst h hl
    (Array.to_slice (Array.make 3#usize [a0, a1, a2])) (some 3#usize) as ⟨ res, hres ⟩
  have hnot_lt : ¬ ((3#usize).val < (Array.to_slice (Array.make 3#usize [a0, a1, a2])).length) := by
    simp [Array.to_slice, Slice.length]
  simp at hres
  rcases hres with ⟨ r, rfl, hr ⟩
  refine ⟨ r, rfl, ?_ ⟩
  have hnest : logDesc.nesting = 3 := by decide +kernel
  have h0' := hashTreeRoot40At_of_root _ hash 2 _ _ _ (by decide) ha0
  have ha1' : hashTreeRoot40 (PackingMode40.toSpec mode) hash (.list bytes32Desc 4)
      (.seq (l.topics.val.map fun t => .bytes (bytes t.val))) = .ok (bytes a1.val) := by
    simpa [bytes32Desc, eip8141.MAX_TOPICS_PER_LOG, alloc.vec.Vec.deref] using ha1
  have h1' := hashTreeRoot40At_of_root _ hash 2 _ _ _ (by decide) ha1'
  have ha2' : hashTreeRoot40 (PackingMode40.toSpec mode) hash progressiveByteListDesc (byteListToValue l.data) =
      .ok (bytes a2.val) := by
    simpa [progressiveByteListDesc, byteListToValue, alloc.vec.Vec.deref] using ha2
  have h2' := hashTreeRoot40At_of_root _ hash 2 _ _ _ (by decide) ha2'
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  have hlay : merkleLayout40 (PackingMode40.toSpec mode) logDesc (logToValue l) =
      .ok (MerkleLayout.nesting
        [some (executionAddressDesc, .bytes (bytes l.address.val)),
         some (.list bytes32Desc 4, .seq (l.topics.val.map fun t => .bytes (bytes t.val))),
         some (progressiveByteListDesc, byteListToValue l.data)]
        (some 3) none) := by
    simp [logDesc, logToValue, merkleLayout40]
  rw [hlay]; dsimp only
  have hch : layoutChunks40At (PackingMode40.toSpec mode) hash 2
      (MerkleLayout.nesting
        [some (executionAddressDesc, .bytes (bytes l.address.val)),
         some (.list bytes32Desc 4, .seq (l.topics.val.map fun t => .bytes (bytes t.val))),
         some (progressiveByteListDesc, byteListToValue l.data)]
        (some 3) none) = .ok #[bytes a0.val, bytes a1.val, bytes a2.val] := by
    simp [layoutChunks40At, MerkleLayout.nesting, executionAddressDesc, uint256ToValue, h0', h1', h2', Bind.bind, Except.bind, pure, Except.pure]
  rw [hch]
  simp only [MerkleLayout.nesting]
  have hr' : merkleizeBounded40 hash #[bytes a0.val, bytes a1.val, bytes a2.val] (some 3) =
      .ok (bytes r.val) := by
    simpa [chunksOf40, Array.to_slice] using hr
  rw [hr']

include hl in
private theorem basic_frame_receipt_logs_loop.spec (mode : merkle40.PackingMode40)
    (v : alloc.vec.Vec eip8141.Log) (acc : alloc.vec.Vec Node40) (i : Std.Usize)
    (hi : i.val ≤ v.val.length)
    (hb : ∀ l ∈ v.val, LogBounded l)
    (hacc : acc.val.length = i.val)
    (hinv : ∀ k (hk : k < i.val),
        hashTreeRoot40 (PackingMode40.toSpec mode) hash logDesc
          (logToValue (v.val[k]'(by omega))) = .ok (bytes (acc.val[k]'(by omega)).val)) :
    eip8141.basic_frame_receipt_root_40_loop inst h mode v acc i none ⦃ res err =>
      err = none ∧ res.val.length = v.val.length ∧
      ∀ k (hk : k < v.val.length) (hk' : k < res.val.length),
        hashTreeRoot40 (PackingMode40.toSpec mode) hash logDesc
          (logToValue (v.val[k]'hk)) = .ok (bytes (res.val[k]'hk').val) ⦄ := by
  unfold eip8141.basic_frame_receipt_root_40_loop
  dsimp only
  spec_split
  · rename_i hlt
    have hi_lt : i.val < v.val.length := by scalar_tac
    simp [core.option.Option.is_none]
    step as ⟨ l, hlv ⟩
    have hlb : LogBounded l := hb l (by rw [hlv]; exact List.getElem_mem hi_lt)
    step with log_root_40.spec inst h hl mode l hlb as ⟨ rl, r1, h_rl_eq, hr1 ⟩
    subst h_rl_eq
    dsimp only
    have hpush_max : acc.val.length < UScalar.max .Usize := by
      have := v.property; scalar_tac
    step as ⟨ acc1, hacc1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply basic_frame_receipt_logs_loop.spec mode v acc1 i1 (by scalar_tac) hb (by rw [hacc1]; simp [hacc, hi1])
    intro k hk
    by_cases hki : k < i.val
    · have hget : ∀ h, acc1.val[k]'h = acc.val[k]'(by omega) := fun h => by
        have hq : acc1.val[k]? = acc.val[k]? := by
          rw [hacc1, List.getElem?_append_left (by omega)]
        rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by omega)] at hq
        exact Option.some.inj hq
      rw [hget]; exact hinv k hki
    · have hkeq : k = i.val := by omega
      subst hkeq
      have hget : ∀ h, acc1.val[i.val]'h = r1 := fun h => by
        have hq : acc1.val[i.val]? = some r1 := by
          rw [hacc1, List.getElem?_append_right (by omega)]
          simp [hacc]
        rw [List.getElem?_eq_getElem h] at hq
        exact Option.some.inj hq
      rw [hget, ← hlv]; exact hr1
  · simp only [WP.spec_ok]
    have hdone : i.val = v.val.length := by scalar_tac
    refine ⟨ rfl, by omega, fun k hk _ => hinv k (by omega) ⟩
termination_by v.val.length - i.val
decreasing_by scalar_decr_tac

include hl in
theorem basic_frame_receipt_root_40.spec (mode : merkle40.PackingMode40)
    (rec : eip8141.BasicFrameReceipt) (hb : BasicFrameReceiptBounded rec) :
    eip8141.basic_frame_receipt_root_40 inst h mode rec ⦃ res =>
      ∃ r, res = .Ok r ∧
        hashTreeRoot40 (PackingMode40.toSpec mode) hash basicFrameReceiptDesc
          (basicFrameReceiptToValue rec) = .ok (bytes r.val) ⦄ := by
  rcases hb with ⟨ hllen, hleach ⟩
  unfold eip8141.basic_frame_receipt_root_40
  step with basic_frame_receipt_logs_loop.spec inst h hl mode rec.logs
    (alloc.vec.Vec.with_capacity Node40 (alloc.vec.Vec.len rec.logs)) 0#usize
    (by scalar_tac) hleach (by simp [alloc.vec.Vec.with_capacity]) (fun k hk => by scalar_tac)
    as ⟨ log_roots1, err, herr, hlr_len, hlr_each ⟩
  subst herr
  have hlr_b : (alloc.vec.Vec.deref log_roots1).length < 2 ^ 30 := by
    simp [alloc.vec.Vec.deref, Slice.length]; omega
  step with merkleize_progressive_40.spec inst h hl (alloc.vec.Vec.deref log_roots1) hlr_b
    as ⟨ logs_tree, hlt ⟩
  step with mix_in_length_40.spec inst h hl logs_tree (alloc.vec.Vec.len rec.logs)
    as ⟨ logs_root, hlr ⟩
  step with U8.hash_tree_root_40.spec (hash := hash) rec.status mode as ⟨ a0, ha0 ⟩
  step with frame_gas_amounts_root_40.spec inst h hl mode rec.gas_used as ⟨ rg, a1, h_rg_eq, ha1 ⟩
  subst h_rg_eq
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  simp only [lift, bind_ok]
  step with merkleize_progressive_40.spec inst h hl
    (Array.to_slice (Array.make 3#usize [a0, a1, logs_root]))
    (by simp [Array.to_slice, Slice.length]) as ⟨ root, hroot ⟩
  step with mix_in_active_fields_40_all_true hl root 3#usize (by decide) (by decide)
    as ⟨ res, r, h_res_eq, hr ⟩
  subst h_res_eq
  refine ⟨ r, rfl, ?_ ⟩
  have hlogs_spec : hashTreeRoot40 (PackingMode40.toSpec mode) hash
      (.progressiveList logDesc none) (.seq (rec.logs.val.map logToValue)) =
      .ok (bytes logs_root.val) := by
    have hln : (Desc.progressiveList logDesc none).nesting = 4 := by decide +kernel
    have hmapM : (rec.logs.val.map fun l => some (logDesc, logToValue l)).mapM (m := Except Err)
        (fun slot => match slot with
          | none => .ok zeroNode40
          | some (s, v) => hashTreeRoot40At (PackingMode40.toSpec mode) hash 3 s v) =
        .ok (log_roots1.val.map fun n => bytes n.val) := by
      have hgen : ∀ (ls : List eip8141.Log) (ns : List Node40),
          ns.length = ls.length →
          (∀ k (hk : k < ls.length) (hk' : k < ns.length),
            hashTreeRoot40 (PackingMode40.toSpec mode) hash logDesc
              (logToValue (ls[k]'hk)) = .ok (bytes (ns[k]'hk').val)) →
          (ls.map fun l => some (logDesc, logToValue l)).mapM (m := Except Err)
            (fun slot => match slot with
              | none => .ok zeroNode40
              | some (s, v) => hashTreeRoot40At (PackingMode40.toSpec mode) hash 3 s v) =
            .ok (ns.map fun n => bytes n.val) := by
        intro ls
        induction ls with
        | nil => intro ns hl _; cases ns with | nil => rfl | cons _ _ => simp at hl
        | cons l ls ih =>
          intro ns hl heach
          cases ns with | nil => simp at hl | cons n ns =>
          have h0 := hashTreeRoot40At_of_root _ hash 3 logDesc (logToValue l) (bytes n.val)
            (by decide +kernel) (heach 0 (by simp) (by simp))
          have htail := ih ns (by simpa using hl) (fun k hk hk' => heach (k + 1) (by simpa using hk) (by simpa using hk'))
          simp only [List.map_cons, List.mapM_cons, h0, Bind.bind, Except.bind, pure, Except.pure, htail]
      exact hgen rec.logs.val log_roots1.val hlr_len hlr_each
    unfold hashTreeRoot40
    rw [hln]
    unfold hashTreeRoot40At
    simp only [merkleLayout40, boundCheck, sequenceLayout40, show logDesc.isBasic = false by decide,
      Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def, List.length_map]
    have hch_l : layoutChunks40At (PackingMode40.toSpec mode) hash 3
        (MerkleLayout.nesting (rec.logs.val.map fun l => some (logDesc, logToValue l))
          none (some (lengthWord40 rec.logs.val.length))) =
        .ok (log_roots1.val.map fun n => bytes n.val).toArray := by
      unfold layoutChunks40At; simp only [MerkleLayout.nesting]; erw [hmapM]
    rw [hch_l]
    simp [MerkleLayout.nesting]
    have hcd : (alloc.vec.Vec.deref log_roots1).val = log_roots1.val := by simp [alloc.vec.Vec.deref]
    have hlen_l : (alloc.vec.Vec.len rec.logs).val = rec.logs.val.length := rfl
    rw [hlr, hlt, hcd, hlen_l]
  have hnest : basicFrameReceiptDesc.nesting = 5 := by decide +kernel
  have h0' := hashTreeRoot40At_of_root _ hash 4 _ _ _ (by decide) ha0
  have h1' := hashTreeRoot40At_of_root _ hash 4 _ _ _ (by decide +kernel) ha1
  have h2' := hashTreeRoot40At_of_root _ hash 4 _ _ _ (by decide +kernel) hlogs_spec
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  have hlay : merkleLayout40 (PackingMode40.toSpec mode) basicFrameReceiptDesc (basicFrameReceiptToValue rec) =
      .ok (MerkleLayout.nesting
        [some (.uint 1, .uint rec.status.val),
         some (frameGasAmountsDesc, frameGasAmountsToValue rec.gas_used),
         some (.progressiveList logDesc none, .seq (rec.logs.val.map logToValue))]
        none (some (activeFieldsWord40 [true, true, true]))) := by
    simp [basicFrameReceiptDesc, basicFrameReceiptToValue, merkleLayout40, layoutSlots, placeSlots, List.replicate]
  rw [hlay]; dsimp only
  have hch : layoutChunks40At (PackingMode40.toSpec mode) hash 4
      (MerkleLayout.nesting
        [some (.uint 1, .uint rec.status.val),
         some (frameGasAmountsDesc, frameGasAmountsToValue rec.gas_used),
         some (.progressiveList logDesc none, .seq (rec.logs.val.map logToValue))]
        none (some (activeFieldsWord40 [true, true, true]))) =
      .ok #[bytes a0.val, bytes a1.val, bytes logs_root.val] := by
    simp [layoutChunks40At, MerkleLayout.nesting, executionAddressDesc, uint256ToValue, h0', h1', h2', Bind.bind, Except.bind, pure, Except.pure]
  rw [hch]
  simp [MerkleLayout.nesting]
  have hroot' : bytes root.val = merkleizeProgressive40 hash
      [bytes a0.val, bytes a1.val, bytes logs_root.val] := by
    simpa [Array.to_slice] using hroot
  rw [hr, hroot']; rfl

include hl in
theorem frame_receipt_root_40.spec (mode : merkle40.PackingMode40)
    (fr : eip8141.FrameReceipt) (hb : FrameReceiptBounded fr) :
    eip8141.frame_receipt_root_40 inst h mode fr ⦃ res =>
      ∃ r, res = .Ok r ∧
        hashTreeRoot40 (PackingMode40.toSpec mode) hash frameReceiptDesc
          (frameReceiptToValue fr) = .ok (bytes r.val) ⦄ := by
  cases fr with | Basic inner =>
  unfold eip8141.frame_receipt_root_40
  step with basic_frame_receipt_root_40.spec inst h hl mode inner hb as ⟨ ri, innerRoot, h_ri_eq, hinner ⟩
  subst h_ri_eq
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with mix_in_selector_40.spec inst h hl innerRoot eip8141.UNION_SELECTOR_BASIC as ⟨ res, hres ⟩
  have hsel1 : eip8141.UNION_SELECTOR_BASIC.val = 1 := by simp [eip8141.UNION_SELECTOR_BASIC]
  have hvalid : ¬ (eip8141.UNION_SELECTOR_BASIC.val = 0 ∨ 127 < eip8141.UNION_SELECTOR_BASIC.val) := by
    rw [hsel1]; decide
  rw [ite_eq_right hvalid] at hres
  rcases hres with ⟨ r, rfl, w, hw, hr ⟩
  refine ⟨ r, rfl, ?_ ⟩
  have hnest : frameReceiptDesc.nesting = 6 := by decide +kernel
  have hinner' := hashTreeRoot40At_of_root _ hash 5 _ _ _ (by decide +kernel) hinner
  rw [hsel1] at hw
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  have hlay : merkleLayout40 (PackingMode40.toSpec mode) frameReceiptDesc (frameReceiptToValue (.Basic inner)) =
      .ok (MerkleLayout.nesting [some (basicFrameReceiptDesc, basicFrameReceiptToValue inner)] (some 1) (some w)) := by
    simp [frameReceiptDesc, frameReceiptToValue, merkleLayout40, lookupOption, hw]
  rw [hlay]; dsimp only
  have hch : layoutChunks40At (PackingMode40.toSpec mode) hash 5
      (MerkleLayout.nesting [some (basicFrameReceiptDesc, basicFrameReceiptToValue inner)] (some 1) (some w)) =
      .ok #[bytes innerRoot.val] := by
    simp [layoutChunks40At, MerkleLayout.nesting, executionAddressDesc, uint256ToValue, hinner', Bind.bind, Except.bind, pure, Except.pure]
  rw [hch]
  simp only [MerkleLayout.nesting, merkleizeBounded40, show ¬ (1 < (#[bytes innerRoot.val] : _root_.Array Bytes).size) by simp,
    ↓reduceIte, depthFor_one, subtreeRoot_zero, padded]
  simp [hr]

include hl in
private theorem frame_tx_receipt_loop.spec (mode : merkle40.PackingMode40)
    (v : alloc.vec.Vec eip8141.FrameReceipt) (acc : alloc.vec.Vec Node40) (i : Std.Usize)
    (hi : i.val ≤ v.val.length)
    (hb : ∀ fr ∈ v.val, FrameReceiptBounded fr)
    (hacc : acc.val.length = i.val)
    (hinv : ∀ k (hk : k < i.val),
        hashTreeRoot40 (PackingMode40.toSpec mode) hash frameReceiptDesc
          (frameReceiptToValue (v.val[k]'(by omega))) = .ok (bytes (acc.val[k]'(by omega)).val)) :
    eip8141.frame_tx_receipt_root_40_loop inst h mode v acc i none ⦃ res err =>
      err = none ∧ res.val.length = v.val.length ∧
      ∀ k (hk : k < v.val.length) (hk' : k < res.val.length),
        hashTreeRoot40 (PackingMode40.toSpec mode) hash frameReceiptDesc
          (frameReceiptToValue (v.val[k]'hk)) = .ok (bytes (res.val[k]'hk').val) ⦄ := by
  unfold eip8141.frame_tx_receipt_root_40_loop
  dsimp only
  spec_split
  · rename_i hlt
    have hi_lt : i.val < v.val.length := by scalar_tac
    simp [core.option.Option.is_none]
    step as ⟨ fr, hfrv ⟩
    have hfrb : FrameReceiptBounded fr := hb fr (by rw [hfrv]; exact List.getElem_mem hi_lt)
    step with frame_receipt_root_40.spec inst h hl mode fr hfrb as ⟨ rr, r1, h_rr_eq, hr1 ⟩
    subst h_rr_eq
    dsimp only
    have hpush_max : acc.val.length < UScalar.max .Usize := by
      have := v.property; scalar_tac
    step as ⟨ acc1, hacc1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply frame_tx_receipt_loop.spec mode v acc1 i1 (by scalar_tac) hb (by rw [hacc1]; simp [hacc, hi1])
    intro k hk
    by_cases hki : k < i.val
    · have hget : ∀ h, acc1.val[k]'h = acc.val[k]'(by omega) := fun h => by
        have hq : acc1.val[k]? = acc.val[k]? := by
          rw [hacc1, List.getElem?_append_left (by omega)]
        rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by omega)] at hq
        exact Option.some.inj hq
      rw [hget]; exact hinv k hki
    · have hkeq : k = i.val := by omega
      subst hkeq
      have hget : ∀ h, acc1.val[i.val]'h = r1 := fun h => by
        have hq : acc1.val[i.val]? = some r1 := by
          rw [hacc1, List.getElem?_append_right (by omega)]
          simp [hacc]
        rw [List.getElem?_eq_getElem h] at hq
        exact Option.some.inj hq
      rw [hget, ← hfrv]; exact hr1
  · simp only [WP.spec_ok]
    have hdone : i.val = v.val.length := by scalar_tac
    refine ⟨ rfl, by omega, fun k hk _ => hinv k (by omega) ⟩
termination_by v.val.length - i.val
decreasing_by scalar_decr_tac

include hl in
theorem frame_tx_receipt_root_40.spec (mode : merkle40.PackingMode40)
    (rec : eip8141.FrameTransactionReceipt) (hb : FrameTxReceiptBounded rec) :
    eip8141.frame_tx_receipt_root_40 inst h mode rec ⦃ res =>
      ∃ r, res = .Ok r ∧
        hashTreeRoot40 (PackingMode40.toSpec mode) hash frameTxReceiptDesc
          (frameTxReceiptToValue rec) = .ok (bytes r.val) ⦄ := by
  rcases hb with ⟨ hflen, hfeach ⟩
  unfold eip8141.frame_tx_receipt_root_40
  step with frame_tx_receipt_loop.spec inst h hl mode rec.frame_receipts
    (alloc.vec.Vec.with_capacity Node40 (alloc.vec.Vec.len rec.frame_receipts)) 0#usize
    (by scalar_tac) hfeach (by simp [alloc.vec.Vec.with_capacity]) (fun k hk => by scalar_tac)
    as ⟨ rec_roots1, err, herr, hrr_len, hrr_each ⟩
  subst herr
  have hrr_b : (alloc.vec.Vec.deref rec_roots1).length < 2 ^ 30 := by
    simp [alloc.vec.Vec.deref, Slice.length]; omega
  step with merkleize_progressive_40.spec inst h hl (alloc.vec.Vec.deref rec_roots1) hrr_b
    as ⟨ recs_tree, hrt ⟩
  step with mix_in_length_40.spec inst h hl recs_tree (alloc.vec.Vec.len rec.frame_receipts)
    as ⟨ recs_root, hrr ⟩
  step with U64.hash_tree_root_40.spec (hash := hash) rec.cumulative_gas_used mode as ⟨ a0, ha0 ⟩
  step with ByteVector.hash_tree_root_40.spec hl rec.payer mode as ⟨ a1, ha1 ⟩
  simp only [lift, bind_ok]
  step with merkleize_progressive_40.spec inst h hl
    (Array.to_slice (Array.make 3#usize [a0, a1, recs_root]))
    (by simp [Array.to_slice, Slice.length]) as ⟨ root, hroot ⟩
  step with mix_in_active_fields_40_all_true hl root 3#usize (by decide) (by decide)
    as ⟨ res, r, h_res_eq, hr ⟩
  subst h_res_eq
  refine ⟨ r, rfl, ?_ ⟩
  have hrecs_spec : hashTreeRoot40 (PackingMode40.toSpec mode) hash
      (.progressiveList frameReceiptDesc none) (.seq (rec.frame_receipts.val.map frameReceiptToValue)) =
      .ok (bytes recs_root.val) := by
    have hrn : (Desc.progressiveList frameReceiptDesc none).nesting = 7 := by decide +kernel
    have hmapM : (rec.frame_receipts.val.map fun fr => some (frameReceiptDesc, frameReceiptToValue fr)).mapM
        (m := Except Err) (fun slot => match slot with
          | none => .ok zeroNode40
          | some (s, v) => hashTreeRoot40At (PackingMode40.toSpec mode) hash 6 s v) =
        .ok (rec_roots1.val.map fun n => bytes n.val) := by
      have hgen : ∀ (fs : List eip8141.FrameReceipt) (ns : List Node40),
          ns.length = fs.length →
          (∀ k (hk : k < fs.length) (hk' : k < ns.length),
            hashTreeRoot40 (PackingMode40.toSpec mode) hash frameReceiptDesc
              (frameReceiptToValue (fs[k]'hk)) = .ok (bytes (ns[k]'hk').val)) →
          (fs.map fun fr => some (frameReceiptDesc, frameReceiptToValue fr)).mapM (m := Except Err)
            (fun slot => match slot with
              | none => .ok zeroNode40
              | some (s, v) => hashTreeRoot40At (PackingMode40.toSpec mode) hash 6 s v) =
            .ok (ns.map fun n => bytes n.val) := by
        intro fs
        induction fs with
        | nil => intro ns hl _; cases ns with | nil => rfl | cons _ _ => simp at hl
        | cons fr fs ih =>
          intro ns hl heach
          cases ns with | nil => simp at hl | cons n ns =>
          have h0 := hashTreeRoot40At_of_root _ hash 6 frameReceiptDesc (frameReceiptToValue fr) (bytes n.val)
            (by decide +kernel) (heach 0 (by simp) (by simp))
          have htail := ih ns (by simpa using hl) (fun k hk hk' => heach (k + 1) (by simpa using hk) (by simpa using hk'))
          simp only [List.map_cons, List.mapM_cons, h0, Bind.bind, Except.bind, pure, Except.pure, htail]
      exact hgen rec.frame_receipts.val rec_roots1.val hrr_len hrr_each
    unfold hashTreeRoot40
    rw [hrn]
    unfold hashTreeRoot40At
    simp only [merkleLayout40, boundCheck, sequenceLayout40, show frameReceiptDesc.isBasic = false by decide,
      Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def, List.length_map]
    have hch_r : layoutChunks40At (PackingMode40.toSpec mode) hash 6
        (MerkleLayout.nesting (rec.frame_receipts.val.map fun fr => some (frameReceiptDesc, frameReceiptToValue fr))
          none (some (lengthWord40 rec.frame_receipts.val.length))) =
        .ok (rec_roots1.val.map fun n => bytes n.val).toArray := by
      unfold layoutChunks40At; simp only [MerkleLayout.nesting]; erw [hmapM]
    rw [hch_r]
    simp [MerkleLayout.nesting]
    have hcd : (alloc.vec.Vec.deref rec_roots1).val = rec_roots1.val := by simp [alloc.vec.Vec.deref]
    have hlen_r : (alloc.vec.Vec.len rec.frame_receipts).val = rec.frame_receipts.val.length := rfl
    rw [hrr, hrt, hcd, hlen_r]
  have hnest : frameTxReceiptDesc.nesting = 8 := by decide +kernel
  have h0' := hashTreeRoot40At_of_root _ hash 7 _ _ _ (by decide) ha0
  have h1' := hashTreeRoot40At_of_root _ hash 7 _ _ _ (by decide) ha1
  have h2' := hashTreeRoot40At_of_root _ hash 7 _ _ _ (by decide +kernel) hrecs_spec
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  have hlay : merkleLayout40 (PackingMode40.toSpec mode) frameTxReceiptDesc (frameTxReceiptToValue rec) =
      .ok (MerkleLayout.nesting
        [some (.uint 8, .uint rec.cumulative_gas_used.val),
         some (executionAddressDesc, .bytes (bytes rec.payer.val)),
         some (.progressiveList frameReceiptDesc none, .seq (rec.frame_receipts.val.map frameReceiptToValue))]
        none (some (activeFieldsWord40 [true, true, true]))) := by
    simp [frameTxReceiptDesc, frameTxReceiptToValue, merkleLayout40, layoutSlots, placeSlots, List.replicate]
  rw [hlay]; dsimp only
  have hch : layoutChunks40At (PackingMode40.toSpec mode) hash 7
      (MerkleLayout.nesting
        [some (.uint 8, .uint rec.cumulative_gas_used.val),
         some (executionAddressDesc, .bytes (bytes rec.payer.val)),
         some (.progressiveList frameReceiptDesc none, .seq (rec.frame_receipts.val.map frameReceiptToValue))]
        none (some (activeFieldsWord40 [true, true, true]))) =
      .ok #[bytes a0.val, bytes a1.val, bytes recs_root.val] := by
    simp [layoutChunks40At, MerkleLayout.nesting, executionAddressDesc, uint256ToValue, h0', h1', h2', Bind.bind, Except.bind, pure, Except.pure]
  rw [hch]
  simp [MerkleLayout.nesting]
  have hroot' : bytes root.val = merkleizeProgressive40 hash
      [bytes a0.val, bytes a1.val, bytes recs_root.val] := by
    simpa [Array.to_slice] using hroot
  rw [hr, hroot']; rfl

include hl in
/-- **40-byte root refinement for EIP-8141 `Receipt`.** -/
theorem receipt_root_40.spec (mode : merkle40.PackingMode40)
    (rec : eip8141.Receipt) (hb : ReceiptBounded rec) :
    eip8141.receipt_root_40 inst h mode rec ⦃ res =>
      ∃ r, res = .Ok r ∧
        hashTreeRoot40 (PackingMode40.toSpec mode) hash receiptDesc
          (receiptToValue rec) = .ok (bytes r.val) ⦄ := by
  cases rec with | FrameTx inner =>
  unfold eip8141.receipt_root_40
  step with frame_tx_receipt_root_40.spec inst h hl mode inner hb as ⟨ ri, innerRoot, h_ri_eq, hinner ⟩
  subst h_ri_eq
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with mix_in_selector_40.spec inst h hl innerRoot eip8141.UNION_SELECTOR_BASIC as ⟨ res, hres ⟩
  have hsel1 : eip8141.UNION_SELECTOR_BASIC.val = 1 := by simp [eip8141.UNION_SELECTOR_BASIC]
  have hvalid : ¬ (eip8141.UNION_SELECTOR_BASIC.val = 0 ∨ 127 < eip8141.UNION_SELECTOR_BASIC.val) := by
    rw [hsel1]; decide
  rw [ite_eq_right hvalid] at hres
  rcases hres with ⟨ r, rfl, w, hw, hr ⟩
  refine ⟨ r, rfl, ?_ ⟩
  have hnest : receiptDesc.nesting = 9 := by decide +kernel
  have hinner' := hashTreeRoot40At_of_root _ hash 8 _ _ _ (by decide +kernel) hinner
  rw [hsel1] at hw
  unfold hashTreeRoot40
  rw [hnest]
  unfold hashTreeRoot40At
  have hlay : merkleLayout40 (PackingMode40.toSpec mode) receiptDesc (receiptToValue (.FrameTx inner)) =
      .ok (MerkleLayout.nesting [some (frameTxReceiptDesc, frameTxReceiptToValue inner)] (some 1) (some w)) := by
    simp [receiptDesc, receiptToValue, merkleLayout40, lookupOption, hw]
  rw [hlay]; dsimp only
  have hch : layoutChunks40At (PackingMode40.toSpec mode) hash 8
      (MerkleLayout.nesting [some (frameTxReceiptDesc, frameTxReceiptToValue inner)] (some 1) (some w)) =
      .ok #[bytes innerRoot.val] := by
    simp [layoutChunks40At, MerkleLayout.nesting, executionAddressDesc, uint256ToValue, hinner', Bind.bind, Except.bind, pure, Except.pure]
  rw [hch]
  simp only [MerkleLayout.nesting, merkleizeBounded40, show ¬ (1 < (#[bytes innerRoot.val] : _root_.Array Bytes).size) by simp,
    ↓reduceIte, depthFor_one, subtreeRoot_zero, padded]
  simp [hr]

end Roots

end Libssz.Merkle.Eip8141
