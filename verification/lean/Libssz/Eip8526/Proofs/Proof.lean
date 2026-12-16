module
public import Libssz.Eip8526.Proofs.Pair
public import Mathlib.Data.Nat.Log
@[expose] public section

/-!
# EIP-8526 Merkle branches: generalized indices, `calculate_merkle_root_40` and
`verify_merkle_proof_40`

`crates/ssz-merkle/src/merkle8526/gindex.rs` and `proof.rs`, against EthLib's
`EthLib.Serialization.Ssz.Eip8526` (`gindexDepth40`, `calculateMerkleRoot40`,
`verifyMerkleProof40`):

* `gindex_depth_40` reads the depth of an index from its leading zeros; EthLib's is `log₂`.
* `calculate_merkle_root_40` climbs from the leaf, one branch node per level: bit `i` of the
  index says whether the node at level `i` is a right child, and so whether the branch node
  joins on the left. EthLib's `climbBranch40` is the same climb (`climb` with `combine40`); the
  proof follows it level by level, and uses the compression only through
  `shake256_pair_40.spec` (`combine40` stays opaque).
* `verify_merkle_proof_40` compares the rebuilt root with the expected one.
* `get_branch_indices` lists the siblings on the path of an index.

`verify_merkle_proof_40.binding` composes the agreement with EthLib's
`verifyMerkleProof40_binding`: two different branches that the Rust verifier accepts for one
index and one root give an explicit collision of `shake256_320` on 80-byte inputs.
-/

open Aeneas Aeneas.Std Result
open libssz_eip8526
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Eip8526

/-- EthLib's depth of an index above 0 is `log₂` of it. -/
theorem Verify.gindexDepth40_eq {index : Nat} (h : index ≠ 0) :
    Eip8526.gindexDepth40 index = .ok (Nat.log2 index) := by
  unfold Eip8526.gindexDepth40
  by_cases h1 : index = 1
  · subst h1; simp
  · have h2 : 2 ≤ index := by omega
    have hlog : Nat.log2 index ≠ 0 := by
      rw [Nat.log2_eq_log_two]
      exact Nat.pos_iff_ne_zero.mp (Nat.log_pos (by decide) h2)
    simp only [show ¬ index < 1 by omega, h1, gindexLength, gindexDepth, ↓reduceIte,
      beq_iff_eq]
    show (if Nat.log2 index = 0 then _ else _) = _
    simp [hlog]

/-- EthLib refuses the index 0. -/
theorem Verify.gindexDepth40_zero : ∃ e, Eip8526.gindexDepth40 0 = .error e := by
  simp [Eip8526.gindexDepth40]

/-- The leading zeros of a nonzero `u64` are `63 - log₂`. -/
theorem Verify.leading_zeros_u64 (index : Std.U64) (h : index.val ≠ 0) :
    (core.num.U64.leading_zeros index).val = 63 - Nat.log2 index.val := by
  have hne : index.bv ≠ 0 := by
    intro h0
    apply h
    simp [UScalar.val, h0]
  have hlog : Nat.log 2 index.val < 64 :=
    Nat.log_lt_of_lt_pow (by omega) (by have := index.hBounds; simpa using this)
  rw [Nat.log2_eq_log_two]
  simp only [core.num.U64.leading_zeros, BitVec.leadingZeros, hne, ↓reduceIte]
  simp only [UScalar.val]
  simp
  omega

/-- **`gindex_depth_40` is EthLib's `gindexDepth40`**: `InvalidGeneralizedIndex` for 0, and
`log₂ index` otherwise. -/
@[step]
theorem merkle8526.gindex.gindex_depth_40.spec (index : Std.U64) :
    merkle8526.gindex.gindex_depth_40 index ⦃ r =>
      (index.val = 0 → r = .Err .InvalidGeneralizedIndex) ∧
      (index.val ≠ 0 → ∃ d : Std.Usize, r = .Ok d ∧ d.val = Nat.log2 index.val ∧
        Eip8526.gindexDepth40 index.val = .ok d.val) ⦄ := by
  unfold merkle8526.gindex.gindex_depth_40
  by_cases h0 : index = 0#u64
  · simp only [h0, ↓reduceIte, WP.spec_ok]
    simp
  · have hv : index.val ≠ 0 := by
      intro hv; apply h0; scalar_tac
    simp only [h0, ↓reduceIte, lift, bind_ok]
    have hlz := Verify.leading_zeros_u64 index hv
    have hlog : Nat.log2 index.val < 64 := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_lt_of_lt_pow (by omega) (by have := index.hBounds; simpa using this)
    have hc : (UScalar.cast .Usize (core.num.U64.leading_zeros index)).val =
        63 - Nat.log2 index.val := by
      rw [UScalar.cast_val_eq, hlz]
      apply Nat.mod_eq_of_lt
      rcases System.Platform.numBits_eq with h64 | h64 <;>
        simp only [UScalarTy.numBits, h64] <;> omega
    step as ⟨ d, hd ⟩
    refine ⟨fun h => absurd h hv, fun _ => ⟨d, rfl, ?_, ?_⟩⟩
    · rw [hd, hc]; omega
    · rw [Verify.gindexDepth40_eq hv, hd, hc]; congr 1; omega

/-! ## Rebuilding a root from a branch -/

open EthLib.Cryptography.Merkle (Position climb ordered)

/-- EthLib's climb with the 40-byte node hash, over `Id`: the root a node and its branch rebuild. -/
abbrev Verify.climb40 (p : Position) (node : Bytes) (branch : List Bytes) : Bytes :=
  (climb (m := Id) (fun _ => combineM Eip8526.shake256_320) p node branch).run

/-- `hash_pair` (without the fast kernels) is `combine40`. -/
private theorem hash_pair.spec_proof40 (left right : Node) :
    merkle8526.hash_pair left right ⦃ out =>
      bytes out.val = Eip8526.combine40 (bytes left.val) (bytes right.val) ⦄ := by
  unfold merkle8526.hash_pair
  exact shake256_pair_40.spec left right

/-- One step of the loop: the bit of the index at the current level says on which side the
branch node joins. -/
theorem merkle8526.proof.calculate_merkle_root_40_loop.spec (proof : Slice Node) (index : Std.U64)
    (depth : Std.Usize) (node : Node) (i : Std.Usize) (hd : depth.val = proof.length)
    (h63 : depth.val ≤ 63) (hi : i.val ≤ depth.val) :
    merkle8526.proof.calculate_merkle_root_40_loop proof index depth node i ⦃ out =>
      bytes out.val = Verify.climb40 ⟨i.val, index.val >>> i.val⟩ (bytes node.val)
        ((proof.val.drop i.val).map fun n => bytes n.val) ⦄ := by
  unfold merkle8526.proof.calculate_merkle_root_40_loop
  spec_split
  · rename_i hlt
    have hlt' : i.val < depth.val := by scalar_tac
    step as ⟨ i1, hi1, _ ⟩
    simp only [lift, bind_ok]
    have hlen : i.val < proof.val.length := by simp only [Slice.length] at hd; omega
    have hdrop : proof.val.drop i.val = proof.val[i.val] :: proof.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlen
    have hparent : (⟨i.val, index.val >>> i.val⟩ : Position).parent =
        ⟨i.val + 1, index.val >>> (i.val + 1)⟩ := by
      simp [Position.parent, Nat.shiftRight_succ]
    split
    · rename_i hbit
      have hb : (index.val >>> i.val) % 2 = 1 := by
        have := congrArg UScalar.val hbit
        simpa [UScalar.val_and, hi1, Nat.and_one_is_mod] using this
      step as ⟨ a, ha ⟩
      step with hash_pair.spec_proof40 as ⟨ node1, hnode1 ⟩
      step as ⟨ i3, hi3 ⟩
      apply WP.spec_mono (merkle8526.proof.calculate_merkle_root_40_loop.spec proof index depth
        node1 i3 hd h63
        (by omega))
      intro out hout
      rw [hout, hi3, hdrop, List.map_cons, Verify.climb40, Verify.climb40, Eip8526.climb40_cons,
        hparent]
      simp only [ordered, Position.isLeft, hb, hnode1, ha]
      simp
    · rename_i hbit
      have hb : (index.val >>> i.val) % 2 = 0 := by
        have h' : ¬ (i1 &&& 1#u64).val = 1 := fun h => hbit (by scalar_tac)
        simp [UScalar.val_and, hi1, Nat.and_one_is_mod] at h'
        omega
      step as ⟨ a, ha ⟩
      step with hash_pair.spec_proof40 as ⟨ node1, hnode1 ⟩
      step as ⟨ i3, hi3 ⟩
      apply WP.spec_mono (merkle8526.proof.calculate_merkle_root_40_loop.spec proof index depth
        node1 i3 hd h63
        (by omega))
      intro out hout
      rw [hout, hi3, hdrop, List.map_cons, Verify.climb40, Verify.climb40, Eip8526.climb40_cons,
        hparent]
      simp only [ordered, Position.isLeft, hb, hnode1, ha]
      simp
  · rename_i hge
    have : i.val = depth.val := by scalar_tac
    have hnil : proof.val.drop i.val = [] := by
      simp only [Slice.length] at hd; simp [this, hd]
    simp only [WP.spec_ok, hnil, List.map_nil, Verify.climb40, Eip8526.climb40_nil]
termination_by depth.val - i.val
decreasing_by all_goals scalar_tac

/-- EthLib's width checks pass on 40-byte nodes: `calculateMerkleRoot40` of nodes is its
unchecked version. -/
theorem Verify.calculateMerkleRoot40_nodes (leaf : Node) (proof : List Node) (index : Nat) :
    Eip8526.calculateMerkleRoot40 (bytes leaf.val) (proof.map fun n => bytes n.val) index =
      Eip8526.calculateMerkleRootUnchecked40 (bytes leaf.val) (proof.map fun n => bytes n.val)
        index := by
  have hl : Eip8526.checkChunk40 (bytes leaf.val) = .ok () :=
    Eip8526.checkChunk40_ok_iff.mpr (by simp)
  have hp : Eip8526.checkChunks40 (proof.map fun n => bytes n.val) = .ok () :=
    Eip8526.checkChunks40_ok_iff.mpr (by simp)
  simp only [Eip8526.calculateMerkleRoot40, hl, hp]
  rfl

/-- The depth of a `u64` index is below 64. -/
theorem Verify.log2_lt_64 (index : Std.U64) : Nat.log2 index.val < 64 := by
  rw [Nat.log2_eq_log_two]
  by_cases h : index.val = 0
  · simp [h]
  · exact Nat.log_lt_of_lt_pow h (by have := index.hBounds; simpa using this)

theorem Verify.calculateMerkleRootUnchecked40_ok {leaf : Bytes} {proof : List Bytes} {index d : Nat}
    (h : Eip8526.gindexDepth40 index = .ok d) (hl : proof.length = d) :
    Eip8526.calculateMerkleRootUnchecked40 leaf proof index =
      .ok (Eip8526.climbBranch40 index 0 leaf proof) := by
  rw [Eip8526.calculateMerkleRootUnchecked40, h]
  show (if (proof.length != d) = true then _ else _) = _
  simp [hl]
  rfl

theorem Verify.calculateMerkleRootUnchecked40_length {leaf : Bytes} {proof : List Bytes}
    {index d : Nat} (h : Eip8526.gindexDepth40 index = .ok d) (hl : proof.length ≠ d) :
    Eip8526.calculateMerkleRootUnchecked40 leaf proof index =
      .error (.branchLength d proof.length) := by
  rw [Eip8526.calculateMerkleRootUnchecked40, h]
  show (if (proof.length != d) = true then _ else _) = _
  have : (proof.length != d) = true := by simpa using hl
  simp only [this, ↓reduceIte]
  rfl

theorem Verify.calculateMerkleRootUnchecked40_index {leaf : Bytes} {proof : List Bytes}
    {index : Nat}
    {e : Err} (h : Eip8526.gindexDepth40 index = .error e) :
    Eip8526.calculateMerkleRootUnchecked40 leaf proof index = .error e := by
  simp only [Eip8526.calculateMerkleRootUnchecked40, h]
  rfl

/-- The climb of the Rust loop from level 0 is EthLib's `climbBranch40`. -/
theorem Verify.climbBranch40_eq (index : Nat) (node : Bytes) (branch : List Bytes) :
    Eip8526.climbBranch40 index 0 node branch = Verify.climb40 ⟨0, index >>> 0⟩ node branch :=
  rfl

/-- **`calculate_merkle_root_40` is EthLib's `calculateMerkleRoot40`**: the same root, or an
error on both sides. The errors are `InvalidGeneralizedIndex` for the index 0 and
`ProofLengthMismatch` for a branch whose length is not the depth of the index. -/
@[step]
theorem merkle8526.proof.calculate_merkle_root_40.spec (leaf : Node) (proof : Slice Node)
    (index : Std.U64) :
    merkle8526.proof.calculate_merkle_root_40 leaf proof index ⦃ r =>
      Agrees40 r (Eip8526.calculateMerkleRoot40 (bytes leaf.val)
        (proof.val.map fun n => bytes n.val) index.val) ∧
      (index.val = 0 → r = .Err .InvalidGeneralizedIndex) ∧
      (index.val ≠ 0 → proof.length ≠ Nat.log2 index.val →
        r = .Err .ProofLengthMismatch) ∧
      (index.val ≠ 0 → proof.length = Nat.log2 index.val → ∃ root, r = .Ok root) ⦄ := by
  unfold merkle8526.proof.calculate_merkle_root_40
  step with merkle8526.gindex.gindex_depth_40.spec as ⟨ r, hr0, hr1 ⟩
  rw [Verify.calculateMerkleRoot40_nodes]
  by_cases h0 : index.val = 0
  · obtain rfl := hr0 h0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    refine ⟨?_, by simp, by simp [h0], by simp [h0]⟩
    obtain ⟨e, he⟩ : ∃ e, Eip8526.gindexDepth40 index.val = .error e := by
      rw [h0]; exact Verify.gindexDepth40_zero
    exact ⟨e, Verify.calculateMerkleRootUnchecked40_index he⟩
  · obtain ⟨d, rfl, hd, hdepth⟩ := hr1 h0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    by_cases hlen : proof.length = Nat.log2 index.val
    · have hne : ¬ (Slice.len proof != d) = true := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not]; scalar_tac
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have h63 : d.val ≤ 63 := by have := Verify.log2_lt_64 index; omega
      step with merkle8526.proof.calculate_merkle_root_40_loop.spec proof index d leaf 0#usize
        (by omega) h63
        (by simp) as ⟨ node, hnode ⟩
      refine ⟨?_, by simp [h0], by simp [hlen], fun _ _ => ⟨node, rfl⟩⟩
      have hlen' : (proof.val.map fun n => bytes n.val).length = d.val := by
        simp only [Slice.length] at hlen
        simp [hlen, hd]
      simp only [Agrees40]
      rw [Verify.calculateMerkleRootUnchecked40_ok hdepth hlen', Verify.climbBranch40_eq, hnode]
      simp
    · have hne : (Slice.len proof != d) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; apply hlen; scalar_tac
      simp only [hne, ↓reduceIte, WP.spec_ok]
      refine ⟨?_, by simp [h0], by simp, by simp [hlen]⟩
      have hlen' : (proof.val.map fun n => bytes n.val).length ≠ d.val := by
        simp only [Slice.length] at hlen
        simpa [hd] using hlen
      exact ⟨_, Verify.calculateMerkleRootUnchecked40_length hdepth hlen'⟩

/-! ## Verifying a branch -/

theorem Verify.allM_ok {α : Type} (f : α → Bool) (l : List α) :
    List.allM (m := Result) (fun x => ok (f x)) l = ok (l.all f) := by
  exact List.allM_pure

theorem Verify.zip_all_eq (l1 l2 : List Std.U8) (hl : l1.length = l2.length) :
    ((l1.zip l2).all fun x => decide (x.1.val = x.2.val)) = decide (l1 = l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp_all
  | cons x t ih =>
    cases l2 with
    | nil => simp at hl
    | cons y u =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.zip_cons_cons, List.all_cons, ih u hl, List.cons.injEq]
      by_cases hxy : x = y
      · subst hxy; simp
      · have : x.val ≠ y.val := fun h => hxy (UScalar.eq_of_val_eq h)
        simp [hxy, this]

/-- Comparing two `[u8; 40]` with `==` tells whether they are equal. -/
theorem Verify.array_eq_u8 (a b : Node) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  simp only [Array.length, Array.property, ↓reduceIte]
  have hab : decide (a = b) = decide (a.val = b.val) :=
    decide_eq_decide.mpr ⟨fun h => h ▸ rfl, Aeneas.Std.Array.ext a b⟩
  simp [liftFun2, Verify.allM_ok]
  rw [hab]
  exact Verify.zip_all_eq a.val b.val (by simp)

/-- `bytes` is injective. -/
theorem Verify.bytes_inj {l1 l2 : List Std.U8} (h : bytes l1 = bytes l2) : l1 = l2 := by
  have h1 : (l1.map byte).toArray = (l2.map byte).toArray := congrArg ByteArray.data h
  have h2 : l1.map byte = l2.map byte := by simpa using congrArg Array.toList h1
  refine List.map_injective_iff.mpr ?_ h2
  intro x y hxy
  have : x.bv = y.bv := by simpa [byte] using hxy
  obtain ⟨xb⟩ := x
  obtain ⟨yb⟩ := y
  subst this
  rfl

/-- Two nodes are equal exactly when their bytes are. -/
theorem Verify.node_bytes_inj {a b : Node} (h : bytes a.val = bytes b.val) : a = b :=
  Aeneas.Std.Array.ext a b (Verify.bytes_inj h)

/-- EthLib's `==` on the bytes of two nodes is the equality of the nodes. -/
theorem Verify.node_beq (a b : Node) : (bytes a.val == bytes b.val) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : bytes a.val ≠ bytes b.val := fun he => h (Verify.node_bytes_inj he)
    simp [h, this]

/-- EthLib's width check of the root passes on a node. -/
theorem Verify.verifyMerkleProof40_nodes (leaf root : Node) (proof : List Node) (index : Nat) :
    Eip8526.verifyMerkleProof40 (bytes leaf.val) (proof.map fun n => bytes n.val) index
        (bytes root.val) =
      (Eip8526.calculateMerkleRoot40 (bytes leaf.val) (proof.map fun n => bytes n.val)
        index).map (fun rebuilt => rebuilt == bytes root.val) := by
  have hr : Eip8526.checkChunk40 (bytes root.val) = .ok () :=
    Eip8526.checkChunk40_ok_iff.mpr (by simp)
  simp only [Eip8526.verifyMerkleProof40, hr]
  cases Eip8526.calculateMerkleRoot40 (bytes leaf.val) (proof.map fun n => bytes n.val) index <;>
    rfl

/-- **`verify_merkle_proof_40` is EthLib's `verifyMerkleProof40`**: the same verdict, or an
error on both sides (`InvalidGeneralizedIndex` for the index 0, `ProofLengthMismatch` for a
branch of the wrong length). -/
@[step]
theorem merkle8526.proof.verify_merkle_proof_40.spec (leaf : Node) (proof : Slice Node)
    (index : Std.U64) (root : Node) :
    merkle8526.proof.verify_merkle_proof_40 leaf proof index root ⦃ r =>
      (match r with
        | .Ok b => Eip8526.verifyMerkleProof40 (bytes leaf.val)
            (proof.val.map fun n => bytes n.val) index.val (bytes root.val) = .ok b
        | .Err _ => ∃ e, Eip8526.verifyMerkleProof40 (bytes leaf.val)
            (proof.val.map fun n => bytes n.val) index.val (bytes root.val) = .error e) ∧
      (index.val = 0 → r = .Err .InvalidGeneralizedIndex) ∧
      (index.val ≠ 0 → proof.length ≠ Nat.log2 index.val →
        r = .Err .ProofLengthMismatch) ⦄ := by
  unfold merkle8526.proof.verify_merkle_proof_40
  step with merkle8526.proof.calculate_merkle_root_40.spec as ⟨ r, hagree, h0, hlen, _ ⟩
  rw [Verify.verifyMerkleProof40_nodes]
  cases r with
  | Ok node =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Verify.array_eq_u8, WP.spec_ok]
    have hroot : Eip8526.calculateMerkleRoot40 (bytes leaf.val)
        (proof.val.map fun n => bytes n.val) index.val = .ok (bytes node.val) := hagree
    refine ⟨?_, fun h => by simpa using h0 h, fun h1 h2 => by simpa using hlen h1 h2⟩
    rw [hroot]
    show Except.ok (bytes node.val == bytes root.val) = _
    rw [Verify.node_beq]
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    obtain ⟨e', he'⟩ := hagree
    refine ⟨⟨e', by rw [he']; rfl⟩, fun h => ?_, fun h1 h2 => ?_⟩
    · have : e = .InvalidGeneralizedIndex := by simpa using h0 h
      rw [this]
    · have : e = .ProofLengthMismatch := by simpa using hlen h1 h2
      rw [this]

/-! ## The indices of a branch -/

/-- `try_vec_with_capacity` gives an empty vector: the reservation succeeds in the model. -/
theorem Verify.try_vec_with_capacity_u64 (cap : Std.Usize) :
    merkle8526.try_vec_with_capacity Std.U64 cap = ok (.Ok (alloc.vec.Vec.new Std.U64)) := by
  simp [merkle8526.try_vec_with_capacity, alloc.vec.Vec.try_reserve_exact]

/-- The loop appends the siblings on the path from `i` up to the root, from the bottom. -/
theorem merkle8526.gindex.get_branch_indices_loop.spec (out : alloc.vec.Vec Std.U64) (i : Std.U64)
    (hcap : out.length + Nat.log2 i.val < Usize.max) :
    merkle8526.gindex.get_branch_indices_loop out i ⦃ v =>
      v.val.map (·.val) = out.val.map (·.val) ++
        (List.range (Nat.log2 i.val)).map fun k => (i.val >>> k) ^^^ 1 ⦄ := by
  unfold merkle8526.gindex.get_branch_indices_loop
  spec_split
  · rename_i hgt
    have hi : 2 ≤ i.val := by scalar_tac
    have hlog : Nat.log2 (i.val >>> 1) = Nat.log2 i.val - 1 := by
      rw [Nat.shiftRight_one, Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base]
    have hpos : 1 ≤ Nat.log2 i.val := by
      rw [Nat.log2_eq_log_two]; exact Nat.log_pos (by decide) hi
    simp only [lift, bind_ok]
    step as ⟨ out1, hout1 ⟩
    step as ⟨ i2, hi2, _ ⟩
    apply WP.spec_mono (merkle8526.gindex.get_branch_indices_loop.spec out1 i2 (by
      simp only [alloc.vec.Vec.length] at hcap ⊢
      rw [hout1, hi2, hlog]
      simp only [List.length_append, List.length_singleton]
      omega))
    intro v hv
    rw [hv, hout1, hi2, hlog]
    have hr : List.range (Nat.log2 i.val) =
        0 :: (List.range (Nat.log2 i.val - 1)).map (· + 1) := by
      obtain ⟨n, hn⟩ : ∃ n, Nat.log2 i.val = n + 1 := ⟨Nat.log2 i.val - 1, by omega⟩
      rw [hn, List.range_succ_eq_map]; simp
    rw [hr]
    simp only [List.map_cons, List.map_append, List.map_nil, List.map_map, Function.comp_def,
      UScalar.val_xor, Nat.shiftRight_zero, List.append_assoc, List.singleton_append]
    congr 2
    apply List.map_congr_left
    intro a _
    rw [← Nat.shiftRight_add, Nat.add_comm 1 a]
  · rename_i hle
    have hlog : Nat.log2 i.val = 0 := by
      rw [Nat.log2_eq_log_two]; exact Nat.log_of_lt (by scalar_tac)
    simp [WP.spec_ok, hlog]
termination_by i.val
decreasing_by simp_all [IScalar.toNat]; scalar_tac

/-- **`get_branch_indices`**: the indices of the siblings on the path from `index` up to the
root, from the bottom (`index ^ 1`, `(index >> 1) ^ 1`, …), as many as its depth;
`InvalidGeneralizedIndex` for 0. -/
@[step]
theorem merkle8526.gindex.get_branch_indices.spec (index : Std.U64) :
    merkle8526.gindex.get_branch_indices index ⦃ r =>
      (index.val = 0 → r = .Err .InvalidGeneralizedIndex) ∧
      (index.val ≠ 0 → ∃ v : alloc.vec.Vec Std.U64, r = .Ok v ∧
        v.val.map (·.val) = (List.range (Nat.log2 index.val)).map
          (fun k => (index.val >>> k) ^^^ 1) ∧
        v.length = Nat.log2 index.val) ⦄ := by
  unfold merkle8526.gindex.get_branch_indices
  step with merkle8526.gindex.gindex_depth_40.spec as ⟨ r, hr0, hr1 ⟩
  by_cases h0 : index.val = 0
  · obtain rfl := hr0 h0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨by simp, fun h => absurd h0 h⟩
  · obtain ⟨d, rfl, hd, _⟩ := hr1 h0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      Verify.try_vec_with_capacity_u64]
    have h64 := Verify.log2_lt_64 index
    step with merkle8526.gindex.get_branch_indices_loop.spec (alloc.vec.Vec.new Std.U64) index (by
      simp [alloc.vec.Vec.length, alloc.vec.Vec.new]; scalar_tac) as ⟨ v, hv ⟩
    refine ⟨fun h => absurd h h0, fun _ => ⟨v, rfl, ?_, ?_⟩⟩
    · simpa [alloc.vec.Vec.new] using hv
    · have := congrArg List.length hv
      simpa [alloc.vec.Vec.new, alloc.vec.Vec.length] using this

/-! ## Binding -/

/-- A Rust result of `verify_merkle_proof_40` that is `Ok true` is EthLib's verdict too. -/
theorem Verify.verifyMerkleProof40_of_rust {leaf root : Node} {proof : Slice Node} {index : Std.U64}
    (h : merkle8526.proof.verify_merkle_proof_40 leaf proof index root = ok (.Ok true)) :
    Eip8526.verifyMerkleProof40 (bytes leaf.val) (proof.val.map fun n => bytes n.val) index.val
      (bytes root.val) = .ok true := by
  have hs := merkle8526.proof.verify_merkle_proof_40.spec leaf proof index root
  rw [h, WP.spec_ok] at hs
  exact hs.1

/-- **Constructive binding of `verify_merkle_proof_40`.** Two branches that the Rust verifier
accepts for one index and one root, with different leaves or different branch nodes, give two
different 80-byte inputs of `shake256_320` with the same digest. They are explicit:
`findMessageCollision40` returns them from the messages hashed along the two climbs. -/
theorem merkle8526.proof.verify_merkle_proof_40.binding {leaf₁ leaf₂ root : Node}
    {proof₁ proof₂ : Slice Node} {index : Std.U64}
    (h₁ : merkle8526.proof.verify_merkle_proof_40 leaf₁ proof₁ index root = ok (.Ok true))
    (h₂ : merkle8526.proof.verify_merkle_proof_40 leaf₂ proof₂ index root = ok (.Ok true))
    (hdiff : leaf₁ ≠ leaf₂ ∨ proof₁.val ≠ proof₂.val) :
    ∃ a b,
      Eip8526.findMessageCollision40
        ((Eip8526.climbTree40 ⟨0, index.val >>> 0⟩ (.leaf (bytes leaf₁.val))
          (proof₁.val.map fun n => bytes n.val)).messages Eip8526.shake256_320)
        ((Eip8526.climbTree40 ⟨0, index.val >>> 0⟩ (.leaf (bytes leaf₂.val))
          (proof₂.val.map fun n => bytes n.val)).messages Eip8526.shake256_320) = some (a, b) ∧
      a.size = 80 ∧ b.size = 80 ∧ a ≠ b ∧
      Eip8526.shake256_320 a = Eip8526.shake256_320 b := by
  have hmap : ∀ {p q : List Node}, p ≠ q →
      (p.map fun n => bytes n.val) ≠ (q.map fun n => bytes n.val) := by
    intro p q hpq heq
    exact hpq (List.map_injective_iff.mpr (fun a b h => Verify.node_bytes_inj h) heq)
  have hdiff' : bytes leaf₁.val ≠ bytes leaf₂.val ∨
      (proof₁.val.map fun n => bytes n.val) ≠ (proof₂.val.map fun n => bytes n.val) := by
    rcases hdiff with h | h
    · exact .inl fun he => h (Verify.node_bytes_inj he)
    · exact .inr (hmap h)
  obtain ⟨a, b, hfind, ha, hb, hne, hdig⟩ := Eip8526.verifyMerkleProof40_binding
    (Verify.verifyMerkleProof40_of_rust h₁) (Verify.verifyMerkleProof40_of_rust h₂) hdiff'
  exact ⟨a, b, hfind, ha, hb, hne, hdig⟩

end Libssz.Eip8526
