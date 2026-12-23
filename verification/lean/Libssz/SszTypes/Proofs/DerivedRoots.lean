module
public import Libssz.SszTypes.Proofs.DerivedLists
public import Libssz.SszTypes.Proofs.FixedItems
public import Libssz.SszTypes.Proofs.Blocks
@[expose] public section

/-!
# Roots of `SszList`, `SszVector` and `ProgressiveList` of the derived containers

The root of a list or vector of containers takes the rows of the item type (`Rows`): the roots
of its fields, the bottom level of its tree. This file gives the rows of the derived
containers that had none, with `scripts/rows.py`, and then the root of `SszList`, `SszVector`
and `ProgressiveList` of every derived container with rows except `Deposit` (see the README):
`SszList.composite_root` and its two siblings.

The hypotheses are the invariants of the Rust types (an `SszList` within its limit, an
`SszVector` with its `N` items, `12 · len` within `usize` for `ProgressiveList`), and the item
invariants of the rows: the index lists of `IndexedAttestation` and `AttesterSlashing` within
their limit, and `BlInv` for the bits of `Attestation` and `PendingAttestation`.
-/

open Aeneas Aeneas.Std Result
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz
open Libssz.Merkle

namespace Libssz.SszTypes

section Roots

variable {H : Type} (inst : libssz_merkle.Sha256Hasher H) (h : H) (hl : Lawful inst h)

/-! ## The rows of the containers without them -/

include hl in
/-- **The rows of the tree's `Checkpoint`**: the roots of its 2 fields, the bottom level of its
tree. -/
theorem mCheckpoint.rows :
    Rows inst h libssz_merkle.verif_example.Checkpoint.Insts.Libssz_merkleHashTreeRoot
      (.container Proofs.cpNames Proofs.cpFields) cpV
      (fun x => True) 1 where
  small := by omega
  width := ⟨ 2#usize, rfl, rfl ⟩
  row x row hgood hlen := by
    simp only [libssz_merkle.verif_example.Checkpoint.Insts.Libssz_merkleHashTreeRoot]
    unfold libssz_merkle.verif_example.Checkpoint.Insts.Libssz_merkleHashTreeRoot.hash_tree_root_row
    have hlen' : row.val.length = 2 := hlen
    obtain ⟨ b0, b1, hrowv ⟩ := list_len2 row.val hlen'
    step with U64.hash_tree_root.spec inst h x.epoch as ⟨ a0, h0 ⟩
    step as ⟨ row1, hrow1 ⟩
    have hl1 : row1.length = 2 := by
      rw [hrow1]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hlen
    step with ArrayU8N.hash_tree_root.spec inst h hl x.root as ⟨ a1, h1 ⟩
    step as ⟨ row2, hrow2 ⟩
    have hl2 : row2.length = 2 := by
      rw [hrow2]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl1
    have hrv : row2.val = [a0, a1] := by
      rw [hrow2, hrow1]
      simp only [Slice.set_val_eq, hrowv]
      rfl
    refine ⟨ by simp [Slice.length, hrv], ?_ ⟩
    unfold RowRoot cpV
    rw [hashTreeRoot_container _ _ _ [bytes a0.val, bytes a1.val] rfl
      (by simp only [Proofs.cpFields] at *; simp [h0, h1, Pure.pure, Except.pure, Bind.bind,
        Except.bind])]
    rw [hrv]
    exact container_row_root [a0, a1] 1 (by simp [depthFor])

include hl in
/-- **The rows of the tree's `Fork`**: the roots of its 3 fields, padded with 1 zero root, the
bottom level of its tree. -/
theorem mFork.rows :
    Rows inst h libssz_merkle.verif_example.Fork.Insts.Libssz_merkleHashTreeRoot
      (.container Proofs.forkNames Proofs.forkFields) forkV
      (fun x => True) 2 where
  small := by omega
  width := ⟨ 4#usize, rfl, rfl ⟩
  row x row hgood hlen := by
    simp only [libssz_merkle.verif_example.Fork.Insts.Libssz_merkleHashTreeRoot]
    unfold libssz_merkle.verif_example.Fork.Insts.Libssz_merkleHashTreeRoot.hash_tree_root_row
    have hlen' : row.val.length = 4 := hlen
    obtain ⟨ b0, b1, b2, b3, hrowv ⟩ := list_len4 row.val hlen'
    step with ArrayU8N.hash_tree_root.spec inst h hl x.previous_version as ⟨ a0, h0 ⟩
    step as ⟨ row1, hrow1 ⟩
    have hl1 : row1.length = 4 := by
      rw [hrow1]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hlen
    step with ArrayU8N.hash_tree_root.spec inst h hl x.current_version as ⟨ a1, h1 ⟩
    step as ⟨ row2, hrow2 ⟩
    have hl2 : row2.length = 4 := by
      rw [hrow2]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl1
    step with U64.hash_tree_root.spec inst h x.epoch as ⟨ a2, h2 ⟩
    step as ⟨ row3, hrow3 ⟩
    have hl3 : row3.length = 4 := by
      rw [hrow3]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl2
    step as ⟨ row4, hrow4 ⟩
    have hl4 : row4.length = 4 := by
      rw [hrow4]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl3
    have hrv : row4.val = [a0, a1, a2, zeroNode] := by
      rw [hrow4, hrow3, hrow2, hrow1]
      simp only [Slice.set_val_eq, hrowv]
      rfl
    refine ⟨ by simp [Slice.length, hrv], ?_ ⟩
    unfold RowRoot forkV
    rw [hashTreeRoot_container _ _ _ [bytes a0.val, bytes a1.val, bytes a2.val] rfl
      (by simp only [Proofs.forkFields] at *; simp [h0, h1, h2, Pure.pure, Except.pure, Bind.bind,
        Except.bind])]
    rw [hrv]
    exact container_row_root [a0, a1, a2] 2 (by simp [depthFor])

include hl in
/-- **The rows of the tree's `BeaconBlockHeader`**: the roots of its 5 fields, padded with 3 zero
roots, the bottom level of its tree. -/
theorem mBBH.rows :
    Rows inst h libssz_merkle.verif_example.BeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot
      (.container Proofs.bbhNames Proofs.bbhFields) bbhV
      (fun x => True) 3 where
  small := by omega
  width := ⟨ 8#usize, rfl, rfl ⟩
  row x row hgood hlen := by
    simp only [libssz_merkle.verif_example.BeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot]
    unfold
      libssz_merkle.verif_example.BeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot.hash_tree_root_row
    have hlen' : row.val.length = 8 := hlen
    obtain ⟨ b0, b1, b2, b3, b4, b5, b6, b7, hrowv ⟩ := list_len8 row.val hlen'
    step with U64.hash_tree_root.spec inst h x.slot as ⟨ a0, h0 ⟩
    step as ⟨ row1, hrow1 ⟩
    have hl1 : row1.length = 8 := by
      rw [hrow1]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hlen
    step with U64.hash_tree_root.spec inst h x.proposer_index as ⟨ a1, h1 ⟩
    step as ⟨ row2, hrow2 ⟩
    have hl2 : row2.length = 8 := by
      rw [hrow2]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl1
    step with ArrayU8N.hash_tree_root.spec inst h hl x.parent_root as ⟨ a2, h2 ⟩
    step as ⟨ row3, hrow3 ⟩
    have hl3 : row3.length = 8 := by
      rw [hrow3]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl2
    step with ArrayU8N.hash_tree_root.spec inst h hl x.state_root as ⟨ a3, h3 ⟩
    step as ⟨ row4, hrow4 ⟩
    have hl4 : row4.length = 8 := by
      rw [hrow4]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl3
    step with ArrayU8N.hash_tree_root.spec inst h hl x.body_root as ⟨ a4, h4 ⟩
    step as ⟨ row5, hrow5 ⟩
    have hl5 : row5.length = 8 := by
      rw [hrow5]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl4
    step as ⟨ row6, hrow6 ⟩
    have hl6 : row6.length = 8 := by
      rw [hrow6]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl5
    step as ⟨ row7, hrow7 ⟩
    have hl7 : row7.length = 8 := by
      rw [hrow7]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl6
    step as ⟨ row8, hrow8 ⟩
    have hl8 : row8.length = 8 := by
      rw [hrow8]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl7
    have hrv : row8.val = [a0, a1, a2, a3, a4, zeroNode, zeroNode, zeroNode] := by
      rw [hrow8, hrow7, hrow6, hrow5, hrow4, hrow3, hrow2, hrow1]
      simp only [Slice.set_val_eq, hrowv]
      rfl
    refine ⟨ by simp [Slice.length, hrv], ?_ ⟩
    unfold RowRoot bbhV
    rw [hashTreeRoot_container _ _ _ [bytes a0.val, bytes a1.val, bytes a2.val, bytes a3.val, bytes
      a4.val] rfl
      (by simp only [Proofs.bbhFields] at *; simp [h0, h1, h2, h3, h4, Pure.pure, Except.pure,
        Bind.bind, Except.bind])]
    rw [hrv]
    exact container_row_root [a0, a1, a2, a3, a4] 3 (by simp [depthFor])

include hl in
/-- **The rows of the tree's `AttestationData`**: the roots of its 5 fields, padded with 3 zero
roots, the bottom level of its tree. -/
theorem mAD.rows :
    Rows inst h libssz_merkle.verif_example.AttestationData.Insts.Libssz_merkleHashTreeRoot
      (.container Proofs.adNames Proofs.adFields) adV
      (fun x => True) 3 where
  small := by omega
  width := ⟨ 8#usize, rfl, rfl ⟩
  row x row hgood hlen := by
    simp only [libssz_merkle.verif_example.AttestationData.Insts.Libssz_merkleHashTreeRoot]
    unfold
      libssz_merkle.verif_example.AttestationData.Insts.Libssz_merkleHashTreeRoot.hash_tree_root_row
    have hlen' : row.val.length = 8 := hlen
    obtain ⟨ b0, b1, b2, b3, b4, b5, b6, b7, hrowv ⟩ := list_len8 row.val hlen'
    step with U64.hash_tree_root.spec inst h x.slot as ⟨ a0, h0 ⟩
    step as ⟨ row1, hrow1 ⟩
    have hl1 : row1.length = 8 := by
      rw [hrow1]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hlen
    step with U64.hash_tree_root.spec inst h x.index as ⟨ a1, h1 ⟩
    step as ⟨ row2, hrow2 ⟩
    have hl2 : row2.length = 8 := by
      rw [hrow2]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl1
    step with ArrayU8N.hash_tree_root.spec inst h hl x.beacon_block_root as ⟨ a2, h2 ⟩
    step as ⟨ row3, hrow3 ⟩
    have hl3 : row3.length = 8 := by
      rw [hrow3]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl2
    step with Checkpoint.hash_tree_root.spec inst h hl x.source as ⟨ a3, h3 ⟩
    step as ⟨ row4, hrow4 ⟩
    have hl4 : row4.length = 8 := by
      rw [hrow4]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl3
    step with Checkpoint.hash_tree_root.spec inst h hl x.target as ⟨ a4, h4 ⟩
    step as ⟨ row5, hrow5 ⟩
    have hl5 : row5.length = 8 := by
      rw [hrow5]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl4
    step as ⟨ row6, hrow6 ⟩
    have hl6 : row6.length = 8 := by
      rw [hrow6]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl5
    step as ⟨ row7, hrow7 ⟩
    have hl7 : row7.length = 8 := by
      rw [hrow7]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl6
    step as ⟨ row8, hrow8 ⟩
    have hl8 : row8.length = 8 := by
      rw [hrow8]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl7
    have hrv : row8.val = [a0, a1, a2, a3, a4, zeroNode, zeroNode, zeroNode] := by
      rw [hrow8, hrow7, hrow6, hrow5, hrow4, hrow3, hrow2, hrow1]
      simp only [Slice.set_val_eq, hrowv]
      rfl
    refine ⟨ by simp [Slice.length, hrv], ?_ ⟩
    unfold RowRoot adV
    rw [hashTreeRoot_container _ _ _ [bytes a0.val, bytes a1.val, bytes a2.val, bytes a3.val, bytes
      a4.val] rfl
      (by simp only [Proofs.adFields] at *; simp [h0, h1, h2, h3, h4, Pure.pure, Except.pure,
        Bind.bind, Except.bind])]
    rw [hrv]
    exact container_row_root [a0, a1, a2, a3, a4] 3 (by simp [depthFor])

/-- **The rows of `VoluntaryExit`**: the roots of its 2 fields, the bottom level of its tree. -/
theorem VoluntaryExit.rows :
    Rows inst h libssz_types.verif_example.VoluntaryExit.Insts.Libssz_merkleHashTreeRoot
      (.container veNames veFields) veV
      (fun x => True) 1 where
  small := by omega
  width := ⟨ 2#usize, rfl, rfl ⟩
  row x row hgood hlen := by
    simp only [libssz_types.verif_example.VoluntaryExit.Insts.Libssz_merkleHashTreeRoot]
    unfold
      libssz_types.verif_example.VoluntaryExit.Insts.Libssz_merkleHashTreeRoot.hash_tree_root_row
    simp only [libssz_types.U64.Insts.Libssz_merkleHashTreeRoot.hash_tree_root]
    have hlen' : row.val.length = 2 := hlen
    obtain ⟨ b0, b1, hrowv ⟩ := list_len2 row.val hlen'
    step with U64.hash_tree_root.spec inst h x.epoch as ⟨ a0, h0 ⟩
    step as ⟨ row1, hrow1 ⟩
    have hl1 : row1.length = 2 := by
      rw [hrow1]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hlen
    step with U64.hash_tree_root.spec inst h x.validator_index as ⟨ a1, h1 ⟩
    step as ⟨ row2, hrow2 ⟩
    have hl2 : row2.length = 2 := by
      rw [hrow2]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl1
    have hrv : row2.val = [a0, a1] := by
      rw [hrow2, hrow1]
      simp only [Slice.set_val_eq, hrowv]
      rfl
    refine ⟨ by simp [Slice.length, hrv], ?_ ⟩
    unfold RowRoot veV
    rw [hashTreeRoot_container _ _ _ [bytes a0.val, bytes a1.val] rfl
      (by simp only [veFields] at *; simp [h0, h1, Pure.pure, Except.pure, Bind.bind, Except.bind])]
    rw [hrv]
    exact container_row_root [a0, a1] 1 (by simp [depthFor])

include hl in
/-- **The rows of `SignedBeaconBlockHeader`**: the roots of its 2 fields, the bottom level of its
tree. -/
theorem SignedBeaconBlockHeader.rows :
    Rows inst h libssz_types.verif_example.SignedBeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot
      (.container sbhNames sbhFields) sbhV
      (fun x => True) 1 where
  small := by omega
  width := ⟨ 2#usize, rfl, rfl ⟩
  row x row hgood hlen := by
    simp only [libssz_types.verif_example.SignedBeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot]
    unfold
      libssz_types.verif_example.SignedBeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot.hash_tree_root_row
    simp only [libssz_types.ArrayU8N.Insts.Libssz_merkleHashTreeRoot.hash_tree_root,
      libssz_types.libssz_merkle.verif_example.BeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot.hash_tree_root]
    have hlen' : row.val.length = 2 := hlen
    obtain ⟨ b0, b1, hrowv ⟩ := list_len2 row.val hlen'
    step with BeaconBlockHeader.hash_tree_root.spec inst h hl x.message as ⟨ a0, h0 ⟩
    step as ⟨ row1, hrow1 ⟩
    have hl1 : row1.length = 2 := by
      rw [hrow1]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hlen
    step with ArrayU8N.hash_tree_root.spec inst h hl x.signature as ⟨ a1, h1 ⟩
    step as ⟨ row2, hrow2 ⟩
    have hl2 : row2.length = 2 := by
      rw [hrow2]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl1
    have hrv : row2.val = [a0, a1] := by
      rw [hrow2, hrow1]
      simp only [Slice.set_val_eq, hrowv]
      rfl
    refine ⟨ by simp [Slice.length, hrv], ?_ ⟩
    unfold RowRoot sbhV
    rw [hashTreeRoot_container _ _ _ [bytes a0.val, bytes a1.val] rfl
      (by simp only [sbhFields] at *; simp [h0, h1, Pure.pure, Except.pure, Bind.bind,
        Except.bind])]
    rw [hrv]
    exact container_row_root [a0, a1] 1 (by simp [depthFor])

include hl in
/-- **The rows of `IndexedAttestation`** (requires its index list within its limit): the roots of
its 3 fields, padded with 1 zero root, the bottom level of its tree. -/
theorem IndexedAttestation.rows :
    Rows inst h libssz_types.verif_example.IndexedAttestation.Insts.Libssz_merkleHashTreeRoot
      (.container iaNames iaFields) iaV
      (fun x => x.attesting_indices.length ≤ 2048) 2 where
  small := by omega
  width := ⟨ 4#usize, rfl, rfl ⟩
  row x row hgood hlen := by
    simp only [libssz_types.verif_example.IndexedAttestation.Insts.Libssz_merkleHashTreeRoot]
    unfold
      libssz_types.verif_example.IndexedAttestation.Insts.Libssz_merkleHashTreeRoot.hash_tree_root_row
    simp only [libssz_types.ArrayU8N.Insts.Libssz_merkleHashTreeRoot.hash_tree_root,
      libssz_types.libssz_merkle.verif_example.AttestationData.Insts.Libssz_merkleHashTreeRoot.hash_tree_root]
    have hai := hgood
    have hlen' : row.val.length = 4 := hlen
    obtain ⟨ b0, b1, b2, b3, hrowv ⟩ := list_len4 row.val hlen'
    step with SszListU64.hash_tree_root.spec inst h hl x.attesting_indices hai (by scalar_tac) as ⟨
      a0, h0 ⟩
    step as ⟨ row1, hrow1 ⟩
    have hl1 : row1.length = 4 := by
      rw [hrow1]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hlen
    step with AttestationData.hash_tree_root.spec inst h hl x.data as ⟨ a1, h1 ⟩
    step as ⟨ row2, hrow2 ⟩
    have hl2 : row2.length = 4 := by
      rw [hrow2]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl1
    step with ArrayU8N.hash_tree_root.spec inst h hl x.signature as ⟨ a2, h2 ⟩
    step as ⟨ row3, hrow3 ⟩
    have hl3 : row3.length = 4 := by
      rw [hrow3]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl2
    step as ⟨ row4, hrow4 ⟩
    have hl4 : row4.length = 4 := by
      rw [hrow4]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl3
    have hrv : row4.val = [a0, a1, a2, zeroNode] := by
      rw [hrow4, hrow3, hrow2, hrow1]
      simp only [Slice.set_val_eq, hrowv]
      rfl
    refine ⟨ by simp [Slice.length, hrv], ?_ ⟩
    unfold RowRoot iaV uintSeqV
    rw [hashTreeRoot_container _ _ _ [bytes a0.val, bytes a1.val, bytes a2.val] rfl
      (by simp only [iaFields] at *; simp [h0, h1, h2, Pure.pure, Except.pure, Bind.bind,
        Except.bind])]
    rw [hrv]
    exact container_row_root [a0, a1, a2] 2 (by simp [depthFor])

include hl in
/-- **The rows of `DepositData`**: the roots of its 4 fields, the bottom level of its tree. -/
theorem DepositData.rows :
    Rows inst h libssz_types.verif_example.DepositData.Insts.Libssz_merkleHashTreeRoot
      (.container ddNames ddFields) ddV
      (fun x => True) 2 where
  small := by omega
  width := ⟨ 4#usize, rfl, rfl ⟩
  row x row hgood hlen := by
    simp only [libssz_types.verif_example.DepositData.Insts.Libssz_merkleHashTreeRoot]
    unfold libssz_types.verif_example.DepositData.Insts.Libssz_merkleHashTreeRoot.hash_tree_root_row
    simp only [libssz_types.ArrayU8N.Insts.Libssz_merkleHashTreeRoot.hash_tree_root,
      libssz_types.U64.Insts.Libssz_merkleHashTreeRoot.hash_tree_root]
    have hlen' : row.val.length = 4 := hlen
    obtain ⟨ b0, b1, b2, b3, hrowv ⟩ := list_len4 row.val hlen'
    step with ArrayU8N.hash_tree_root.spec inst h hl x.pubkey as ⟨ a0, h0 ⟩
    step as ⟨ row1, hrow1 ⟩
    have hl1 : row1.length = 4 := by
      rw [hrow1]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hlen
    step with ArrayU8N.hash_tree_root.spec inst h hl x.withdrawal_credentials as ⟨ a1, h1 ⟩
    step as ⟨ row2, hrow2 ⟩
    have hl2 : row2.length = 4 := by
      rw [hrow2]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl1
    step with U64.hash_tree_root.spec inst h x.amount as ⟨ a2, h2 ⟩
    step as ⟨ row3, hrow3 ⟩
    have hl3 : row3.length = 4 := by
      rw [hrow3]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl2
    step with ArrayU8N.hash_tree_root.spec inst h hl x.signature as ⟨ a3, h3 ⟩
    step as ⟨ row4, hrow4 ⟩
    have hl4 : row4.length = 4 := by
      rw [hrow4]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl3
    have hrv : row4.val = [a0, a1, a2, a3] := by
      rw [hrow4, hrow3, hrow2, hrow1]
      simp only [Slice.set_val_eq, hrowv]
      rfl
    refine ⟨ by simp [Slice.length, hrv], ?_ ⟩
    unfold RowRoot ddV
    rw [hashTreeRoot_container _ _ _ [bytes a0.val, bytes a1.val, bytes a2.val, bytes a3.val] rfl
      (by simp only [ddFields] at *; simp [h0, h1, h2, h3, Pure.pure, Except.pure, Bind.bind,
        Except.bind])]
    rw [hrv]
    exact container_row_root [a0, a1, a2, a3] 2 (by simp [depthFor])

/-! ## `SszList`, `SszVector` and `ProgressiveList` -/

include hl in
/-- **`SszList` of the tree's `Checkpoint`**: the `hash_tree_root` is EthLib's, one node per item,
when the list is within its limit. -/
theorem SszListMerkleCheckpoint.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_merkle.verif_example.Checkpoint N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.verif_example.Checkpoint.Insts.Libssz_merkleHashTreeRoot
      libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container Proofs.cpNames Proofs.cpFields) N.val)
        (.seq (l.val.map cpV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_merkle.verif_example.Checkpoint.Insts.Libssz_merkleHashTreeRoot
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode
    rfl _ rfl cpV _ 1 (mCheckpoint.rows inst h hl)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector` of the tree's `Checkpoint`**: the `hash_tree_root` is EthLib's, one node per item,
when the vector holds its `N` items. -/
theorem SszVectorMerkleCheckpoint.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_merkle.verif_example.Checkpoint N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.verif_example.Checkpoint.Insts.Libssz_merkleHashTreeRoot
      libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container Proofs.cpNames Proofs.cpFields) N.val)
        (.seq (v.val.map cpV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_merkle.verif_example.Checkpoint.Insts.Libssz_merkleHashTreeRoot
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode
    rfl _ rfl cpV _ 1 (mCheckpoint.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList` of the tree's `Checkpoint`**: the `hash_tree_root` is EthLib's, one node per
item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListMerkleCheckpoint.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_merkle.verif_example.Checkpoint)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.verif_example.Checkpoint.Insts.Libssz_merkleHashTreeRoot
      libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container Proofs.cpNames Proofs.cpFields) none)
        (.seq (l.val.map cpV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_merkle.verif_example.Checkpoint.Insts.Libssz_merkleHashTreeRoot
    libssz_merkle.verif_example.Checkpoint.Insts.LibsszEncodeSszEncode
    rfl _ rfl cpV _ 1 (mCheckpoint.rows inst h hl)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList` of the tree's `Fork`**: the `hash_tree_root` is EthLib's, one node per item, when
the list is within its limit. -/
theorem SszListMerkleFork.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_merkle.verif_example.Fork N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.verif_example.Fork.Insts.Libssz_merkleHashTreeRoot
      libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container Proofs.forkNames Proofs.forkFields) N.val)
        (.seq (l.val.map forkV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_merkle.verif_example.Fork.Insts.Libssz_merkleHashTreeRoot
    libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode
    rfl _ rfl forkV _ 2 (mFork.rows inst h hl)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector` of the tree's `Fork`**: the `hash_tree_root` is EthLib's, one node per item, when
the vector holds its `N` items. -/
theorem SszVectorMerkleFork.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_merkle.verif_example.Fork N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.verif_example.Fork.Insts.Libssz_merkleHashTreeRoot
      libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container Proofs.forkNames Proofs.forkFields) N.val)
        (.seq (v.val.map forkV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_merkle.verif_example.Fork.Insts.Libssz_merkleHashTreeRoot
    libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode
    rfl _ rfl forkV _ 2 (mFork.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList` of the tree's `Fork`**: the `hash_tree_root` is EthLib's, one node per item,
when `12 · len` fits in a `usize`. -/
theorem ProgressiveListMerkleFork.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_merkle.verif_example.Fork)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.verif_example.Fork.Insts.Libssz_merkleHashTreeRoot
      libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container Proofs.forkNames Proofs.forkFields) none)
        (.seq (l.val.map forkV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_merkle.verif_example.Fork.Insts.Libssz_merkleHashTreeRoot
    libssz_merkle.verif_example.Fork.Insts.LibsszEncodeSszEncode
    rfl _ rfl forkV _ 2 (mFork.rows inst h hl)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList` of the tree's `BeaconBlockHeader`**: the `hash_tree_root` is EthLib's, one node per
item, when the list is within its limit. -/
theorem SszListMerkleBeaconBlockHeader.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_merkle.verif_example.BeaconBlockHeader N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.verif_example.BeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot
      libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container Proofs.bbhNames Proofs.bbhFields) N.val)
        (.seq (l.val.map bbhV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode
    rfl _ rfl bbhV _ 3 (mBBH.rows inst h hl)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector` of the tree's `BeaconBlockHeader`**: the `hash_tree_root` is EthLib's, one node
per item, when the vector holds its `N` items. -/
theorem SszVectorMerkleBeaconBlockHeader.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_merkle.verif_example.BeaconBlockHeader N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.verif_example.BeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot
      libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container Proofs.bbhNames Proofs.bbhFields) N.val)
        (.seq (v.val.map bbhV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode
    rfl _ rfl bbhV _ 3 (mBBH.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList` of the tree's `BeaconBlockHeader`**: the `hash_tree_root` is EthLib's, one
node per item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListMerkleBeaconBlockHeader.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_merkle.verif_example.BeaconBlockHeader)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.verif_example.BeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot
      libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container Proofs.bbhNames Proofs.bbhFields) none)
        (.seq (l.val.map bbhV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot
    libssz_merkle.verif_example.BeaconBlockHeader.Insts.LibsszEncodeSszEncode
    rfl _ rfl bbhV _ 3 (mBBH.rows inst h hl)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszVector` of the tree's `Validator`**: the `hash_tree_root` is EthLib's, one node per item,
when the vector holds its `N` items. -/
theorem SszVectorMerkleValidator.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_merkle.verif_example.Validator N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.verif_example.Validator.Insts.Libssz_merkleHashTreeRoot
      libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container Proofs.valNames Proofs.valFields) N.val)
        (.seq (v.val.map valV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_merkle.verif_example.Validator.Insts.Libssz_merkleHashTreeRoot
    libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode
    rfl _ rfl valV _ 3 (Validator.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList` of the tree's `Validator`**: the `hash_tree_root` is EthLib's, one node per
item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListMerkleValidator.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_merkle.verif_example.Validator)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.verif_example.Validator.Insts.Libssz_merkleHashTreeRoot
      libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container Proofs.valNames Proofs.valFields) none)
        (.seq (l.val.map valV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_merkle.verif_example.Validator.Insts.Libssz_merkleHashTreeRoot
    libssz_merkle.verif_example.Validator.Insts.LibsszEncodeSszEncode
    rfl _ rfl valV _ 3 (Validator.rows inst h hl)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList` of the tree's `AttestationData`**: the `hash_tree_root` is EthLib's, one node per
item, when the list is within its limit. -/
theorem SszListMerkleAttestationData.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_merkle.verif_example.AttestationData N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.verif_example.AttestationData.Insts.Libssz_merkleHashTreeRoot
      libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container Proofs.adNames Proofs.adFields) N.val)
        (.seq (l.val.map adV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_merkle.verif_example.AttestationData.Insts.Libssz_merkleHashTreeRoot
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode
    rfl _ rfl adV _ 3 (mAD.rows inst h hl)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector` of the tree's `AttestationData`**: the `hash_tree_root` is EthLib's, one node per
item, when the vector holds its `N` items. -/
theorem SszVectorMerkleAttestationData.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_merkle.verif_example.AttestationData N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.verif_example.AttestationData.Insts.Libssz_merkleHashTreeRoot
      libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container Proofs.adNames Proofs.adFields) N.val)
        (.seq (v.val.map adV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_merkle.verif_example.AttestationData.Insts.Libssz_merkleHashTreeRoot
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode
    rfl _ rfl adV _ 3 (mAD.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList` of the tree's `AttestationData`**: the `hash_tree_root` is EthLib's, one
node per item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListMerkleAttestationData.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_merkle.verif_example.AttestationData)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_merkle.verif_example.AttestationData.Insts.Libssz_merkleHashTreeRoot
      libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container Proofs.adNames Proofs.adFields) none)
        (.seq (l.val.map adV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_merkle.verif_example.AttestationData.Insts.Libssz_merkleHashTreeRoot
    libssz_merkle.verif_example.AttestationData.Insts.LibsszEncodeSszEncode
    rfl _ rfl adV _ 3 (mAD.rows inst h hl)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList` of `Eth1Data`**: the `hash_tree_root` is EthLib's, one node per item, when the list
is within its limit. -/
theorem SszListEth1Data.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.Eth1Data N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.Eth1Data.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container ethNames ethFields) N.val)
        (.seq (l.val.map ethV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_types.verif_example.Eth1Data.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode
    rfl _ rfl ethV _ 2 (Eth1Data.rows inst h hl)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector` of `Eth1Data`**: the `hash_tree_root` is EthLib's, one node per item, when the
vector holds its `N` items. -/
theorem SszVectorEth1Data.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.Eth1Data N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.Eth1Data.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container ethNames ethFields) N.val)
        (.seq (v.val.map ethV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_types.verif_example.Eth1Data.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode
    rfl _ rfl ethV _ 2 (Eth1Data.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList` of `Eth1Data`**: the `hash_tree_root` is EthLib's, one node per item, when
`12 · len` fits in a `usize`. -/
theorem ProgressiveListEth1Data.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_types.verif_example.Eth1Data)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.Eth1Data.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container ethNames ethFields) none)
        (.seq (l.val.map ethV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_types.verif_example.Eth1Data.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.Eth1Data.Insts.LibsszEncodeSszEncode
    rfl _ rfl ethV _ 2 (Eth1Data.rows inst h hl)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList` of `VoluntaryExit`**: the `hash_tree_root` is EthLib's, one node per item, when the
list is within its limit. -/
theorem SszListVoluntaryExit.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.VoluntaryExit N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.VoluntaryExit.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container veNames veFields) N.val)
        (.seq (l.val.map veV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_types.verif_example.VoluntaryExit.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode
    rfl _ rfl veV _ 1 (VoluntaryExit.rows inst h)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector` of `VoluntaryExit`**: the `hash_tree_root` is EthLib's, one node per item, when
the vector holds its `N` items. -/
theorem SszVectorVoluntaryExit.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.VoluntaryExit N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.VoluntaryExit.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container veNames veFields) N.val)
        (.seq (v.val.map veV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_types.verif_example.VoluntaryExit.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode
    rfl _ rfl veV _ 1 (VoluntaryExit.rows inst h)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList` of `VoluntaryExit`**: the `hash_tree_root` is EthLib's, one node per item,
when `12 · len` fits in a `usize`. -/
theorem ProgressiveListVoluntaryExit.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_types.verif_example.VoluntaryExit)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.VoluntaryExit.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container veNames veFields) none)
        (.seq (l.val.map veV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_types.verif_example.VoluntaryExit.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.VoluntaryExit.Insts.LibsszEncodeSszEncode
    rfl _ rfl veV _ 1 (VoluntaryExit.rows inst h)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList` of `SignedVoluntaryExit`**: the `hash_tree_root` is EthLib's, one node per item,
when the list is within its limit. -/
theorem SszListSignedVoluntaryExit.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.SignedVoluntaryExit N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.SignedVoluntaryExit.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container sveNames sveFields) N.val)
        (.seq (l.val.map sveV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_types.verif_example.SignedVoluntaryExit.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode
    rfl _ rfl sveV _ 1 (SignedVoluntaryExit.rows inst h hl)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector` of `SignedVoluntaryExit`**: the `hash_tree_root` is EthLib's, one node per item,
when the vector holds its `N` items. -/
theorem SszVectorSignedVoluntaryExit.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.SignedVoluntaryExit N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.SignedVoluntaryExit.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container sveNames sveFields) N.val)
        (.seq (v.val.map sveV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_types.verif_example.SignedVoluntaryExit.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode
    rfl _ rfl sveV _ 1 (SignedVoluntaryExit.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList` of `SignedVoluntaryExit`**: the `hash_tree_root` is EthLib's, one node per
item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListSignedVoluntaryExit.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_types.verif_example.SignedVoluntaryExit)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.SignedVoluntaryExit.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container sveNames sveFields) none)
        (.seq (l.val.map sveV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_types.verif_example.SignedVoluntaryExit.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.SignedVoluntaryExit.Insts.LibsszEncodeSszEncode
    rfl _ rfl sveV _ 1 (SignedVoluntaryExit.rows inst h hl)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList` of `SignedBeaconBlockHeader`**: the `hash_tree_root` is EthLib's, one node per item,
when the list is within its limit. -/
theorem SszListSignedBeaconBlockHeader.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.SignedBeaconBlockHeader N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.SignedBeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container sbhNames sbhFields) N.val)
        (.seq (l.val.map sbhV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode
    rfl _ rfl sbhV _ 1 (SignedBeaconBlockHeader.rows inst h hl)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector` of `SignedBeaconBlockHeader`**: the `hash_tree_root` is EthLib's, one node per
item, when the vector holds its `N` items. -/
theorem SszVectorSignedBeaconBlockHeader.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.SignedBeaconBlockHeader N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.SignedBeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container sbhNames sbhFields) N.val)
        (.seq (v.val.map sbhV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode
    rfl _ rfl sbhV _ 1 (SignedBeaconBlockHeader.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList` of `SignedBeaconBlockHeader`**: the `hash_tree_root` is EthLib's, one node
per item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListSignedBeaconBlockHeader.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_types.verif_example.SignedBeaconBlockHeader)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.SignedBeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container sbhNames sbhFields) none)
        (.seq (l.val.map sbhV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.SignedBeaconBlockHeader.Insts.LibsszEncodeSszEncode
    rfl _ rfl sbhV _ 1 (SignedBeaconBlockHeader.rows inst h hl)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList` of `ProposerSlashing`**: the `hash_tree_root` is EthLib's, one node per item, when
the list is within its limit. -/
theorem SszListProposerSlashing.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.ProposerSlashing N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.ProposerSlashing.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container psNames psFields) N.val)
        (.seq (l.val.map psV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_types.verif_example.ProposerSlashing.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode
    rfl _ rfl psV _ 1 (ProposerSlashing.rows inst h hl)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector` of `ProposerSlashing`**: the `hash_tree_root` is EthLib's, one node per item, when
the vector holds its `N` items. -/
theorem SszVectorProposerSlashing.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.ProposerSlashing N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.ProposerSlashing.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container psNames psFields) N.val)
        (.seq (v.val.map psV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_types.verif_example.ProposerSlashing.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode
    rfl _ rfl psV _ 1 (ProposerSlashing.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList` of `ProposerSlashing`**: the `hash_tree_root` is EthLib's, one node per
item, when `12 · len` fits in a `usize`. -/
theorem ProgressiveListProposerSlashing.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_types.verif_example.ProposerSlashing)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.ProposerSlashing.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container psNames psFields) none)
        (.seq (l.val.map psV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_types.verif_example.ProposerSlashing.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.ProposerSlashing.Insts.LibsszEncodeSszEncode
    rfl _ rfl psV _ 1 (ProposerSlashing.rows inst h hl)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList` of `DepositData`**: the `hash_tree_root` is EthLib's, one node per item, when the
list is within its limit. -/
theorem SszListDepositData.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.DepositData N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.DepositData.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container ddNames ddFields) N.val)
        (.seq (l.val.map ddV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_types.verif_example.DepositData.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode
    rfl _ rfl ddV _ 2 (DepositData.rows inst h hl)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector` of `DepositData`**: the `hash_tree_root` is EthLib's, one node per item, when the
vector holds its `N` items. -/
theorem SszVectorDepositData.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.DepositData N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.DepositData.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container ddNames ddFields) N.val)
        (.seq (v.val.map ddV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_types.verif_example.DepositData.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode
    rfl _ rfl ddV _ 2 (DepositData.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList` of `DepositData`**: the `hash_tree_root` is EthLib's, one node per item,
when `12 · len` fits in a `usize`. -/
theorem ProgressiveListDepositData.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_types.verif_example.DepositData)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.DepositData.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container ddNames ddFields) none)
        (.seq (l.val.map ddV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_types.verif_example.DepositData.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.DepositData.Insts.LibsszEncodeSszEncode
    rfl _ rfl ddV _ 2 (DepositData.rows inst h hl)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList` of `Withdrawal`**: the `hash_tree_root` is EthLib's, one node per item, when the
list is within its limit. -/
theorem SszListWithdrawal.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.Withdrawal N)
    (hlen : l.length ≤ N.val) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.Withdrawal.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container wdNames wdFields) N.val)
        (.seq (l.val.map wdV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_types.verif_example.Withdrawal.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode
    rfl _ rfl wdV _ 2 (Withdrawal.rows inst h hl)
    l hlen (fun _ _ => trivial)

include hl in
/-- **`SszVector` of `Withdrawal`**: the `hash_tree_root` is EthLib's, one node per item, when the
vector holds its `N` items. -/
theorem SszVectorWithdrawal.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.Withdrawal N)
    (hlen : v.length = N.val) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.Withdrawal.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container wdNames wdFields) N.val)
        (.seq (v.val.map wdV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_types.verif_example.Withdrawal.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode
    rfl _ rfl wdV _ 2 (Withdrawal.rows inst h hl)
    v hlen (fun _ _ => trivial)

include hl in
/-- **`ProgressiveList` of `Withdrawal`**: the `hash_tree_root` is EthLib's, one node per item, when
`12 · len` fits in a `usize`. -/
theorem ProgressiveListWithdrawal.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_types.verif_example.Withdrawal)
    (hcap : 12 * l.length ≤ Usize.max) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.Withdrawal.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container wdNames wdFields) none)
        (.seq (l.val.map wdV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_types.verif_example.Withdrawal.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.Withdrawal.Insts.LibsszEncodeSszEncode
    rfl _ rfl wdV _ 2 (Withdrawal.rows inst h hl)
    l (fun _ _ => trivial) hcap

include hl in
/-- **`SszList` of `IndexedAttestation`**: the `hash_tree_root` is EthLib's, one node per item, when
the list is within its limit, when each item's index list is within its limit of 2048. -/
theorem SszListIndexedAttestation.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.IndexedAttestation N)
    (hlen : l.length ≤ N.val)
    (hgood : ∀ x ∈ l.val, x.attesting_indices.length ≤ 2048) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.IndexedAttestation.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container iaNames iaFields) N.val)
        (.seq (l.val.map iaV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_types.verif_example.IndexedAttestation.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode
    rfl _ rfl iaV _ 2 (IndexedAttestation.rows inst h hl)
    l hlen hgood

include hl in
/-- **`SszVector` of `IndexedAttestation`**: the `hash_tree_root` is EthLib's, one node per item,
when the vector holds its `N` items, when each item's index list is within its limit of 2048. -/
theorem SszVectorIndexedAttestation.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.IndexedAttestation N)
    (hlen : v.length = N.val)
    (hgood : ∀ x ∈ v.val, x.attesting_indices.length ≤ 2048) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.IndexedAttestation.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container iaNames iaFields) N.val)
        (.seq (v.val.map iaV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_types.verif_example.IndexedAttestation.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode
    rfl _ rfl iaV _ 2 (IndexedAttestation.rows inst h hl)
    v hlen hgood

include hl in
/-- **`ProgressiveList` of `IndexedAttestation`**: the `hash_tree_root` is EthLib's, one node per
item, when `12 · len` fits in a `usize`, when each item's index list is within its limit of 2048. -/
theorem ProgressiveListIndexedAttestation.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_types.verif_example.IndexedAttestation)
    (hcap : 12 * l.length ≤ Usize.max)
    (hgood : ∀ x ∈ l.val, x.attesting_indices.length ≤ 2048) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.IndexedAttestation.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container iaNames iaFields) none)
        (.seq (l.val.map iaV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_types.verif_example.IndexedAttestation.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.IndexedAttestation.Insts.LibsszEncodeSszEncode
    rfl _ rfl iaV _ 2 (IndexedAttestation.rows inst h hl)
    l hgood hcap

include hl in
/-- **`SszList` of `AttesterSlashing`**: the `hash_tree_root` is EthLib's, one node per item, when
the list is within its limit, when the two index lists of each item are within their limit of 2048.
-/
theorem SszListAttesterSlashing.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.AttesterSlashing N)
    (hlen : l.length ≤ N.val)
    (hgood : ∀ x ∈ l.val, x.attestation_1.attesting_indices.length ≤ 2048 ∧
        x.attestation_2.attesting_indices.length ≤ 2048) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.AttesterSlashing.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.AttesterSlashing.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container asNames asFields) N.val)
        (.seq (l.val.map asV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_types.verif_example.AttesterSlashing.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.AttesterSlashing.Insts.LibsszEncodeSszEncode
    rfl _ rfl asV _ 1 (AttesterSlashing.rows inst h hl)
    l hlen hgood

include hl in
/-- **`SszVector` of `AttesterSlashing`**: the `hash_tree_root` is EthLib's, one node per item, when
the vector holds its `N` items, when the two index lists of each item are within their limit of
2048. -/
theorem SszVectorAttesterSlashing.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.AttesterSlashing N)
    (hlen : v.length = N.val)
    (hgood : ∀ x ∈ v.val, x.attestation_1.attesting_indices.length ≤ 2048 ∧
        x.attestation_2.attesting_indices.length ≤ 2048) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.AttesterSlashing.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.AttesterSlashing.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container asNames asFields) N.val)
        (.seq (v.val.map asV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_types.verif_example.AttesterSlashing.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.AttesterSlashing.Insts.LibsszEncodeSszEncode
    rfl _ rfl asV _ 1 (AttesterSlashing.rows inst h hl)
    v hlen hgood

include hl in
/-- **`ProgressiveList` of `AttesterSlashing`**: the `hash_tree_root` is EthLib's, one node per
item, when `12 · len` fits in a `usize`, when the two index lists of each item are within their
limit of 2048. -/
theorem ProgressiveListAttesterSlashing.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_types.verif_example.AttesterSlashing)
    (hcap : 12 * l.length ≤ Usize.max)
    (hgood : ∀ x ∈ l.val, x.attestation_1.attesting_indices.length ≤ 2048 ∧
        x.attestation_2.attesting_indices.length ≤ 2048) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.AttesterSlashing.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.AttesterSlashing.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container asNames asFields) none)
        (.seq (l.val.map asV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_types.verif_example.AttesterSlashing.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.AttesterSlashing.Insts.LibsszEncodeSszEncode
    rfl _ rfl asV _ 1 (AttesterSlashing.rows inst h hl)
    l hgood hcap

include hl in
/-- **`SszList` of `Attestation`**: the `hash_tree_root` is EthLib's, one node per item, when the
list is within its limit, when the bits of each item satisfy `BlInv`. -/
theorem SszListAttestation.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.Attestation N)
    (hlen : l.length ≤ N.val)
    (hgood : ∀ x ∈ l.val, BlInv x.aggregation_bits) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.Attestation.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.Attestation.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container attNames attFields) N.val)
        (.seq (l.val.map attV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_types.verif_example.Attestation.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.Attestation.Insts.LibsszEncodeSszEncode
    rfl _ rfl attV _ 2 (Attestation.rows inst h hl)
    l hlen hgood

include hl in
/-- **`SszVector` of `Attestation`**: the `hash_tree_root` is EthLib's, one node per item, when the
vector holds its `N` items, when the bits of each item satisfy `BlInv`. -/
theorem SszVectorAttestation.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.Attestation N)
    (hlen : v.length = N.val)
    (hgood : ∀ x ∈ v.val, BlInv x.aggregation_bits) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.Attestation.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.Attestation.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container attNames attFields) N.val)
        (.seq (v.val.map attV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_types.verif_example.Attestation.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.Attestation.Insts.LibsszEncodeSszEncode
    rfl _ rfl attV _ 2 (Attestation.rows inst h hl)
    v hlen hgood

include hl in
/-- **`ProgressiveList` of `Attestation`**: the `hash_tree_root` is EthLib's, one node per item,
when `12 · len` fits in a `usize`, when the bits of each item satisfy `BlInv`. -/
theorem ProgressiveListAttestation.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_types.verif_example.Attestation)
    (hcap : 12 * l.length ≤ Usize.max)
    (hgood : ∀ x ∈ l.val, BlInv x.aggregation_bits) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.Attestation.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.Attestation.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container attNames attFields) none)
        (.seq (l.val.map attV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_types.verif_example.Attestation.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.Attestation.Insts.LibsszEncodeSszEncode
    rfl _ rfl attV _ 2 (Attestation.rows inst h hl)
    l hgood hcap

include hl in
/-- **`SszList` of `PendingAttestation`**: the `hash_tree_root` is EthLib's, one node per item, when
the list is within its limit, when the bits of each item satisfy `BlInv`. -/
theorem SszListPendingAttestation.hash_tree_root.spec {N : Std.Usize}
    (l : libssz_types.list.SszList libssz_types.verif_example.PendingAttestation N)
    (hlen : l.length ≤ N.val)
    (hgood : ∀ x ∈ l.val, BlInv x.aggregation_bits) :
    libssz_types.list.SszList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.PendingAttestation.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.PendingAttestation.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.list (.container paNames paFields) N.val)
        (.seq (l.val.map paV)) = .ok (bytes r.val) ⦄ :=
  SszList.composite_root inst h hl
    libssz_types.verif_example.PendingAttestation.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.PendingAttestation.Insts.LibsszEncodeSszEncode
    rfl _ rfl paV _ 2 (PendingAttestation.rows inst h hl)
    l hlen hgood

include hl in
/-- **`SszVector` of `PendingAttestation`**: the `hash_tree_root` is EthLib's, one node per item,
when the vector holds its `N` items, when the bits of each item satisfy `BlInv`. -/
theorem SszVectorPendingAttestation.hash_tree_root.spec {N : Std.Usize}
    (v : libssz_types.vector.SszVector libssz_types.verif_example.PendingAttestation N)
    (hlen : v.length = N.val)
    (hgood : ∀ x ∈ v.val, BlInv x.aggregation_bits) :
    libssz_types.vector.SszVector.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.PendingAttestation.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.PendingAttestation.Insts.LibsszEncodeSszEncode inst v h ⦃ r =>
      hashTreeRoot (.vector (.container paNames paFields) N.val)
        (.seq (v.val.map paV)) = .ok (bytes r.val) ⦄ :=
  SszVector.composite_root inst h hl
    libssz_types.verif_example.PendingAttestation.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.PendingAttestation.Insts.LibsszEncodeSszEncode
    rfl _ rfl paV _ 2 (PendingAttestation.rows inst h hl)
    v hlen hgood

include hl in
/-- **`ProgressiveList` of `PendingAttestation`**: the `hash_tree_root` is EthLib's, one node per
item, when `12 · len` fits in a `usize`, when the bits of each item satisfy `BlInv`. -/
theorem ProgressiveListPendingAttestation.hash_tree_root.spec
    (l : libssz_types.progressive_list.ProgressiveList
      libssz_types.verif_example.PendingAttestation)
    (hcap : 12 * l.length ≤ Usize.max)
    (hgood : ∀ x ∈ l.val, BlInv x.aggregation_bits) :
    libssz_types.progressive_list.ProgressiveList.Insts.Libssz_merkleHashTreeRoot.hash_tree_root
      libssz_types.verif_example.PendingAttestation.Insts.Libssz_merkleHashTreeRoot
      libssz_types.verif_example.PendingAttestation.Insts.LibsszEncodeSszEncode inst l h ⦃ r =>
      hashTreeRoot (.progressiveList (.container paNames paFields) none)
        (.seq (l.val.map paV)) = .ok (bytes r.val) ⦄ :=
  ProgressiveList.composite_root inst h hl
    libssz_types.verif_example.PendingAttestation.Insts.Libssz_merkleHashTreeRoot
    libssz_types.verif_example.PendingAttestation.Insts.LibsszEncodeSszEncode
    rfl _ rfl paV _ 2 (PendingAttestation.rows inst h hl)
    l hgood hcap
end Roots

end Libssz.SszTypes
