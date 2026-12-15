module
public import Libssz.Merkle.Proofs.Hasher40
public import Libssz.Merkle.Proofs.Pack
public import EthLib.Serialization.Proofs.Ssz.Merkle.CompactTree40
import all Aeneas.Std.Array.Core
@[expose] public section

/-!
# 40-byte SSZ Merkle Tree, Progressive Merkleization, and Mix-ins

Proves that `merkle40`'s tree, progressive merkleization, and mixing primitives refine
`EthLib.Serialization.Ssz`'s `Scheme40` specification for every `Lawful40` hasher.
-/

open Aeneas Aeneas.Std Result
open libssz_merkle
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Merkle

/-- Map a Rust `PackingMode40` to `EthLib`'s `PackingMode`. -/
def PackingMode40.toSpec : merkle40.PackingMode40 → PackingMode
  | .Padded32 => .padded32
  | .Packed40 => .packed40

/-- Slice of 40-byte nodes as an `EthLib` `Array Bytes`. -/
def chunksOf40 (l : List Node40) : Array Bytes :=
  (l.map fun n => bytes n.val).toArray

@[simp] theorem chunksOf40_size (l : List Node40) : (chunksOf40 l).size = l.length := by
  simp [chunksOf40]

theorem chunksOf40_getElem? (l : List Node40) (k : Nat) :
    (chunksOf40 l)[k]? = l[k]?.map fun n => bytes n.val := by
  simp [chunksOf40]

/-- Top-down subtree of height `d` starting at leaf `s` over 40-byte chunks `C`. -/
def subtreeAt40 (hash : ByteArray → ByteArray) (C : Array Bytes) : Nat → Nat → Bytes
  | 0, s => padded zeroNode40 C s
  | d + 1, s =>
    combine40 hash (subtreeAt40 hash C d s) (subtreeAt40 hash C d (s + 2 ^ d))

theorem subtreeAt40_eq_subtreeRoot (hash : ByteArray → ByteArray) (C : Array Bytes) (d s : Nat) :
    subtreeAt40 hash C d s =
      subtreeRoot (combine40 hash) d (fun i => padded zeroNode40 C (s + i)) := by
  induction d generalizing s with
  | zero => simp [subtreeAt40, subtreeRoot_zero]
  | succ d ih =>
    simp only [subtreeAt40, subtreeRoot_halves, ih]
    congr 1
    apply subtreeRoot_congr
    intro i _
    rw [Nat.add_assoc, Nat.add_comm (2 ^ d) i]

theorem subtreeAt40_zero_root (hash : ByteArray → ByteArray) (C : Array Bytes) (d : Nat) :
    subtreeAt40 hash C d 0 = subtreeRoot (combine40 hash) d (padded zeroNode40 C) := by
  rw [subtreeAt40_eq_subtreeRoot]
  apply subtreeRoot_congr
  intro i _
  simp

theorem subtreeAt40_past (hash : ByteArray → ByteArray) (C : Array Bytes) (d s : Nat)
    (h : C.size ≤ s) :
    subtreeAt40 hash C d s = zeroRoot40 hash d := by
  induction d generalizing s with
  | zero =>
    simp only [subtreeAt40, padded, zeroRoot40, zeroRoot]
    rw [Array.getElem?_eq_none h]; rfl
  | succ d ih =>
    simp only [subtreeAt40, zeroRoot40, zeroRoot]
    rw [ih s h, ih (s + 2 ^ d) (Nat.le_trans h (Nat.le_add_right _ _))]
    rfl

private theorem leaves40 (hash : ByteArray → ByteArray) (l : List Node40) (k : Nat)
    (hk : k < l.length) :
    (l[k]?.map fun n => bytes n.val) = some (subtreeAt40 hash (chunksOf40 l) 0 (k * 2 ^ 0)) := by
  simp only [Nat.pow_zero, Nat.mul_one, subtreeAt40, padded, chunksOf40_getElem?]
  rw [List.getElem?_eq_getElem hk]
  simp

private theorem parentOf40_subtreeAt40 (hash : ByteArray → ByteArray) (C : Array Bytes) (l : Nat)
    (src : List Node40) (zero : Node40)
    (hsrc : ∀ k < src.length,
      (src[k]?.map fun n => bytes n.val) = some (subtreeAt40 hash C l (k * 2 ^ l)))
    (hcov : C.size ≤ src.length * 2 ^ l)
    (hzero : bytes zero.val = zeroRoot40 hash l)
    (j : Nat) (hj : 2 * j < src.length) :
    parentOf40 hash src zero j = subtreeAt40 hash C (l + 1) (j * 2 ^ (l + 1)) := by
  simp only [subtreeAt40]
  unfold parentOf40
  have hidx1 : j * 2 ^ (l + 1) = 2 * j * 2 ^ l := by rw [Nat.pow_succ]; ring
  have hidx2 : 2 * j * 2 ^ l + 2 ^ l = (2 * j + 1) * 2 ^ l := by ring
  rw [hidx1, hidx2]
  apply congrArg₂ (combine40 hash)
  · have h1 := hsrc (2 * j) hj
    rw [List.getElem?_eq_getElem hj] at h1 ⊢
    simpa using h1
  · by_cases h2 : 2 * j + 1 < src.length
    · have h1 := hsrc (2 * j + 1) h2
      rw [List.getElem?_eq_getElem h2] at h1 ⊢
      simpa using h1
    · rw [List.getElem?_eq_none (by omega), Option.map_none, Option.getD_none, hzero,
        subtreeAt40_past hash C l _ (by
          calc C.size ≤ src.length * 2 ^ l := hcov
            _ ≤ (2 * j + 1) * 2 ^ l := Nat.mul_le_mul_right _ (by omega))]

/-! ## `ceil_log2_40` -/

@[step]
theorem ceil_log2_40.spec (count : Std.Usize) :
    merkle40.ceil_log2_40 count ⦃ d => d.val = depthFor count.val ⦄ := by
  unfold merkle40.ceil_log2_40
  spec_split
  · simp only [WP.spec_ok]
    rename_i hle
    have : count.val ≤ 1 := by scalar_tac
    rw [depthFor, ite_eq_left this]; rfl
  · rename_i hgt
    have h2 : 2 ≤ count.val := by scalar_tac
    step as ⟨ i, hi ⟩
    have hi64 : (UScalar.cast .U64 i).val = i.val := by
      rw [UScalar.cast_val_eq]; have := usize_lt i
      exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    simp only [lift, bind_ok]
    have hlog : Nat.log 2 i.val < 64 :=
      Nat.log_lt_of_lt_pow (by scalar_tac) (usize_lt i)
    have hlz : (core.num.U64.leading_zeros (UScalar.cast .U64 i)).val
        = 63 - Nat.log 2 i.val := by
      have htn : (UScalar.cast .U64 i).bv.toNat = i.val := hi64
      have hne : (UScalar.cast .U64 i).bv ≠ 0 := by
        intro h0
        have : i.val = 0 := by rw [← htn, h0]; simp
        scalar_tac
      simp only [core.num.U64.leading_zeros, BitVec.leadingZeros, hne, ↓reduceIte, htn]
      simp only [UScalar.val]
      simp
      omega
    step as ⟨ i3, hi3 ⟩
    have h3 : i3.val = Nat.log 2 i.val + 1 := by rw [hi3, hlz]; omega
    rw [UScalar.cast_val_eq, depthFor_eq_log _ h2, h3, ← hi]
    apply Nat.mod_eq_of_lt
    rcases System.Platform.numBits_eq with h64 | h64 <;>
      simp only [UScalarTy.numBits, h64] <;> omega

/-- Cloning a 40-byte node (`[u8; 40]`) does not change it. -/
theorem clone_node40 (x : Node40) :
    (core.clone.CloneArray 40#usize core.clone.CloneU8).clone x = ok x := by
  simp only [core.array.CloneArray.clone, Array.clone, List.clone]
  rw [mapM_ok]
  simp only [bind_tc_ok]
  congr 1
  exact Aeneas.Std.Array.ext _ _ (by simp)

/-- `ZERO_NODE_40` is `zeroNode40`. -/
theorem bytes_zero_node_40 : bytes merkle40.ZERO_NODE_40.val = zeroNode40 := by
  decide +kernel

section Tree

variable {H : Type} (inst : merkle40.MerkleHasher40 H) (h : H)
variable {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h)

include hl in
theorem real_root_40_loop.spec (C : Array Bytes) (nodes : Slice Node40) (level len : Std.Usize)
    (hlen : 1 ≤ len.val) (hlenN : len.val ≤ nodes.length)
    (hcov1 : (len.val - 1) * 2 ^ level.val < C.size)
    (hcov2 : C.size ≤ len.val * 2 ^ level.val)
    (hnodes : ∀ k < len.val, (nodes.val[k]?.map fun n => bytes n.val) =
      some (subtreeAt40 hash C level.val (k * 2 ^ level.val)))
    (hdepth : level.val + depthFor len.val ≤ 64) :
    merkle40.real_root_40_loop inst h nodes level len ⦃ r =>
      r.length = nodes.length ∧
      (r.val[0]?.map fun n => bytes n.val) =
        some (subtreeAt40 hash C (level.val + depthFor len.val) 0) ⦄ := by
  unfold merkle40.real_root_40_loop
  spec_split
  · rename_i hgt
    have h2 : 2 ≤ len.val := by scalar_tac
    have hd := depthFor_half len.val h2
    have hlev : level.val ≤ 64 := by omega
    have hzspec := hl.zero_hash_40 level hlev
    step with hzspec as ⟨ z, hz ⟩
    step as ⟨ s, back, hs, hslen, hback ⟩
    have hsk : ∀ k < len.val, s.val[k]? = nodes.val[k]? := by
      intro k hk
      rw [hs, List.slice, List.drop_zero, List.getElem?_take]
      simp [hk]
    step with layer_in_place_40.spec hl s z as ⟨ s1, hs1 ⟩
    rcases hs1 with ⟨ hs1len, hs1par ⟩
    step as ⟨ len1, hlen1 ⟩
    step as ⟨ level1, hlevel1 ⟩
    have hl1 : len1.val = (len.val + 1) / 2 := by rw [hlen1, Nat.ceilDiv_eq_add_pred_div]; omega
    have hd1 : level1.val + depthFor len1.val = level.val + depthFor len.val := by
      rw [hlevel1, hl1, hd]; omega
    have hb := hback s1
    have hbl : (back s1).length = nodes.length := by
      simp only [Slice.length, hb, List.length_setSlice!]
    have hbk : ∀ k < len.val, (back s1).val[k]? = s1.val[k]? := by
      intro k hk
      rw [hb, List.setSlice!_getElem?_middle _ _ _ _ ⟨ by omega, by scalar_tac, by scalar_tac ⟩]
      simp
    have hpow : 2 ^ level1.val = 2 * 2 ^ level.val := by rw [hlevel1, Nat.pow_succ]; ring
    apply WP.spec_mono (real_root_40_loop.spec C (back s1) level1 len1 (by omega)
      (by rw [hbl]; omega)
      (by
        rw [hpow]
        calc (len1.val - 1) * (2 * 2 ^ level.val) = (2 * (len1.val - 1)) * 2 ^ level.val := by ring
          _ ≤ (len.val - 1) * 2 ^ level.val := Nat.mul_le_mul_right _ (by omega)
          _ < C.size := hcov1)
      (by
        rw [hpow]
        calc C.size ≤ len.val * 2 ^ level.val := hcov2
          _ ≤ (2 * len1.val) * 2 ^ level.val := Nat.mul_le_mul_right _ (by omega)
          _ = len1.val * (2 * 2 ^ level.val) := by ring)
      (by
        intro k hk
        rw [hbk k (by omega)]
        have hk' : k < (s.val.length + 1) / 2 := by scalar_tac
        rw [hs1par k hk']
        congr 1
        rw [hlevel1]
        exact parentOf40_subtreeAt40 hash C level.val s.val z
          (fun m hm => by rw [hsk m (by scalar_tac)]; exact hnodes m (by scalar_tac))
          (by simpa [hslen] using hcov2) hz k (by scalar_tac))
      (by omega))
    intro r ⟨ hrl, hr0 ⟩
    refine ⟨ by rw [hrl, hbl], ?_ ⟩
    rw [hr0, hd1]
  · simp only [WP.spec_ok]
    rename_i hle
    have h1 : len.val = 1 := by scalar_tac
    rw [h1, depthFor_one, Nat.add_zero]
    exact ⟨ by trivial, by simpa using hnodes 0 (by omega) ⟩
termination_by len.val
decreasing_by scalar_decr_tac

include hl in
theorem real_root_40.spec (C : Array Bytes) (nodes : Slice Node40) (level : Std.Usize)
    (hlen : 1 ≤ nodes.length)
    (hcov1 : (nodes.length - 1) * 2 ^ level.val < C.size)
    (hcov2 : C.size ≤ nodes.length * 2 ^ level.val)
    (hnodes : ∀ k < nodes.length, (nodes.val[k]?.map fun n => bytes n.val) =
      some (subtreeAt40 hash C level.val (k * 2 ^ level.val)))
    (hdepth : level.val + depthFor nodes.length ≤ 64) :
    merkle40.real_root_40 inst h nodes level ⦃ root rest =>
      bytes root.val = subtreeAt40 hash C (level.val + depthFor nodes.length) 0 ∧
      rest.length = nodes.length ⦄ := by
  unfold merkle40.real_root_40
  step with real_root_40_loop.spec inst h hl C nodes level nodes.len hlen (le_refl _)
    hcov1 hcov2 hnodes hdepth as ⟨ nodes1, hl1, hr0 ⟩
  step as ⟨ a, ha ⟩
  refine ⟨ ?_, hl1 ⟩
  rw [List.getElem?_eq_getElem (by scalar_tac), ← ha] at hr0
  simpa using hr0

include hl in
theorem virtual_root_40_loop.spec (C : Array Bytes) (root : Node40) (depth level : Std.Usize)
    (hdepth : depth.val ≤ 64) (hcov : C.size ≤ 2 ^ level.val)
    (hroot : bytes root.val = subtreeAt40 hash C level.val 0)
    (hle : level.val ≤ depth.val) :
    merkle40.virtual_root_40_loop inst h root depth level ⦃ r =>
      bytes r.val = subtreeAt40 hash C depth.val 0 ⦄ := by
  unfold merkle40.virtual_root_40_loop
  spec_split
  · rename_i hlt
    have hlev : level.val ≤ 64 := by scalar_tac
    have hzspec := hl.zero_hash_40 level hlev
    step with hzspec as ⟨ z, hz ⟩
    have hp := hl.hash_pair_40
    step with hp as ⟨ root1, hroot1 ⟩
    step as ⟨ level1, hlevel1 ⟩
    apply virtual_root_40_loop.spec C root1 depth level1 hdepth
      (by
        calc C.size ≤ 2 ^ level.val := hcov
          _ ≤ 2 ^ level1.val := Nat.pow_le_pow_right (by decide) (by omega))
      (by
        rw [hroot1, hlevel1, subtreeAt40, hroot, hz, Nat.zero_add,
          subtreeAt40_past hash C level.val (2 ^ level.val) hcov])
      (by scalar_tac)
  · simp only [WP.spec_ok]
    rename_i hge
    have : level.val = depth.val := by scalar_tac
    rw [← this]; exact hroot
termination_by depth.val - level.val
decreasing_by scalar_decr_tac

include hl in
theorem virtual_root_40.spec (C : Array Bytes) (root : Node40) (len depth : Std.Usize)
    (hC : C.size = len.val) (hdepth : depth.val ≤ 64) (hle : depthFor len.val ≤ depth.val)
    (hroot : bytes root.val = subtreeAt40 hash C (depthFor len.val) 0) :
    merkle40.virtual_root_40 inst h root len depth ⦃ r =>
      bytes r.val = subtreeAt40 hash C depth.val 0 ⦄ := by
  unfold merkle40.virtual_root_40
  step as ⟨ lev, hlev ⟩
  apply virtual_root_40_loop.spec inst h hl C root depth lev hdepth
    (by rw [hlev, hC]; exact le_two_pow_depthFor _) (by rw [hlev]; exact hroot)
    (by rw [hlev]; exact hle)

include hl in
/-- **`merkleize_in_place_40` refines `merkleizeBounded40`** (both success and limit-overflow). -/
theorem merkleize_in_place_40.spec (chunks : Slice Node40) (limit : Option Std.Usize) :
    merkle40.merkleize_in_place_40 inst h chunks limit ⦃ res rest =>
      rest.length = chunks.length ∧
      match limit with
      | some l =>
        if l.val < chunks.length then res = .Err .ChunkCountExceedsLimit
        else ∃ r, res = .Ok r ∧
          merkleizeBounded40 hash (chunksOf40 chunks.val) (some l.val) = .ok (bytes r.val)
      | none =>
        ∃ r, res = .Ok r ∧
          merkleizeBounded40 hash (chunksOf40 chunks.val) none = .ok (bytes r.val) ⦄ := by
  unfold merkle40.merkleize_in_place_40
  cases limit with
  | none =>
    step as ⟨ depth, hdepth ⟩
    have hd64 : depth.val ≤ 64 := by
      rw [hdepth]; exact depthFor_le_64 _ (usize_lt chunks.len)
    step as ⟨ b, hb ⟩
    spec_split
    · rename_i hempty
      have hzspec := hl.zero_hash_40 depth hd64
      step with hzspec as ⟨ z, hz ⟩
      refine ⟨ z, rfl, ?_ ⟩
      have h0 : chunks.length = 0 := by scalar_tac
      have hcl : chunks.len.val = 0 := by simpa [Slice.len, Slice.length] using h0
      simp only [merkleizeBounded40, chunksOf40_size, h0, ← subtreeAt40_zero_root]
      rw [hz, hdepth, hcl, subtreeAt40_past hash (chunksOf40 chunks.val) (depthFor 0) 0 (by simp [h0])]
    · rename_i hne
      have h1 : 1 ≤ chunks.length := by scalar_tac
      have h0 : (0#usize).val = 0 := rfl
      have hC := chunksOf40_size chunks.val
      step with real_root_40.spec inst h hl (chunksOf40 chunks.val) chunks 0#usize h1
        (by simp only [h0, Nat.pow_zero, Nat.mul_one, hC]; scalar_tac)
        (by simp only [h0, Nat.pow_zero, Nat.mul_one, hC]; scalar_tac)
        (fun k hk => leaves40 hash chunks.val k hk) (by simpa [hdepth] using hd64)
        as ⟨ root, rest, hroot, hrest ⟩
      step with virtual_root_40.spec inst h hl (chunksOf40 chunks.val) root chunks.len depth
        (by simp [hC]) hd64 (by rw [hdepth]) (by simpa using hroot)
        as ⟨ r, hr ⟩
      refine ⟨ hrest, r, rfl, ?_ ⟩
      simp only [merkleizeBounded40, chunksOf40_size, ← subtreeAt40_zero_root, hr, hdepth]
      rfl
  | some l =>
    dsimp only
    spec_split
    · rename_i hgt
      simp only [WP.spec_ok]
      have hlt : l.val < chunks.length := by scalar_tac
      simp [hlt]
    · rename_i hle
      have hle' : chunks.length ≤ l.val := by scalar_tac
      have hnot : ¬ (l.val < chunks.length) := by omega
      simp only [hnot, ↓reduceIte]
      step as ⟨ depth, hdepth ⟩
      have hd64 : depth.val ≤ 64 := by
        rw [hdepth]; exact depthFor_le_64 _ (usize_lt l)
      step as ⟨ b, hb ⟩
      spec_split
      · rename_i hempty
        have hzspec := hl.zero_hash_40 depth hd64
        step with hzspec as ⟨ z, hz ⟩
        refine ⟨ z, rfl, ?_ ⟩
        have h0 : chunks.length = 0 := by scalar_tac
        simp only [merkleizeBounded40, chunksOf40_size, hnot, ↓reduceIte, ← subtreeAt40_zero_root]
        rw [hz, hdepth, subtreeAt40_past hash (chunksOf40 chunks.val) (depthFor l.val) 0 (by simp [h0])]
      · rename_i hne
        have h1 : 1 ≤ chunks.length := by scalar_tac
        have h0 : (0#usize).val = 0 := rfl
        have hC := chunksOf40_size chunks.val
        have hn64 : depthFor chunks.length ≤ 64 :=
          depthFor_le_64 _ (usize_lt chunks.len)
        have hdle : depthFor chunks.length ≤ depth.val := by
          rw [hdepth]; exact depthFor_le_depthFor hle'
        step with real_root_40.spec inst h hl (chunksOf40 chunks.val) chunks 0#usize h1
          (by simp only [h0, Nat.pow_zero, Nat.mul_one, hC]; scalar_tac)
          (by simp only [h0, Nat.pow_zero, Nat.mul_one, hC]; scalar_tac)
          (fun k hk => leaves40 hash chunks.val k hk) (by simpa using hn64)
          as ⟨ root, rest, hroot, hrest ⟩
        step with virtual_root_40.spec inst h hl (chunksOf40 chunks.val) root chunks.len depth
          (by simp [hC]) hd64 (by simpa using hdle) (by simpa using hroot)
          as ⟨ r, hr ⟩
        refine ⟨ hrest, r, rfl, ?_ ⟩
        simp only [merkleizeBounded40, chunksOf40_size, hnot, ↓reduceIte,
          ← subtreeAt40_zero_root, hr, hdepth]

include hl in
/-- **`merkleize_40` refines `merkleizeBounded40`** (both success and limit-overflow). -/
theorem merkleize_40.spec (chunks : Slice Node40) (limit : Option Std.Usize) :
    merkle40.merkleize_40 inst h chunks limit ⦃ res =>
      match limit with
      | some l =>
        if l.val < chunks.length then res = .Err .ChunkCountExceedsLimit
        else ∃ r, res = .Ok r ∧
          merkleizeBounded40 hash (chunksOf40 chunks.val) (some l.val) = .ok (bytes r.val)
      | none =>
        ∃ r, res = .Ok r ∧
          merkleizeBounded40 hash (chunksOf40 chunks.val) none = .ok (bytes r.val) ⦄ := by
  have hclone : ∀ x ∈ chunks.val,
      (core.clone.CloneArray 40#usize core.clone.CloneU8).clone x = ok x :=
    fun x _ => clone_node40 x
  have hC := chunksOf40_size chunks.val
  unfold merkle40.merkleize_40
  cases limit with
  | none =>
    step as ⟨ depth, hdepth ⟩
    have hd64 : depth.val ≤ 64 := by
      rw [hdepth]; exact depthFor_le_64 _ (usize_lt chunks.len)
    step as ⟨ b, hb ⟩
    spec_split
    · rename_i hempty
      have hzspec := hl.zero_hash_40 depth hd64
      step with hzspec as ⟨ z, hz ⟩
      refine ⟨ z, rfl, ?_ ⟩
      have h0 : chunks.length = 0 := by scalar_tac
      have hcl : chunks.len.val = 0 := by simpa [Slice.len, Slice.length] using h0
      simp only [merkleizeBounded40, chunksOf40_size, h0, ← subtreeAt40_zero_root]
      rw [hz, hdepth, hcl, subtreeAt40_past hash (chunksOf40 chunks.val) (depthFor 0) 0 (by simp [h0])]
    · rename_i hne
      have h1 : 1 ≤ chunks.length := by scalar_tac
      spec_split
      · rename_i hone
        have hone' : chunks.length = 1 := by scalar_tac
        step as ⟨ a, ha ⟩
        have ha_eq : bytes a.val = subtreeAt40 hash (chunksOf40 chunks.val) (depthFor 1) 0 := by
          rw [depthFor_one]
          have hlv := leaves40 hash chunks.val 0 (by scalar_tac)
          rw [List.getElem?_eq_getElem (by scalar_tac), ← ha] at hlv
          simpa using hlv
        step with virtual_root_40.spec inst h hl (chunksOf40 chunks.val) a 1#usize depth
          (by simp [hC, hone']) hd64 (by simp [depthFor_one]) ha_eq as ⟨ r, hr ⟩
        refine ⟨ r, rfl, ?_ ⟩
        simp only [merkleizeBounded40, chunksOf40_size, ← subtreeAt40_zero_root, hr, hdepth]
        rfl
      · rename_i hnot1
        step as ⟨ buf, hbuf ⟩
        simp only [lift, bind_ok, alloc.vec.Vec.deref_mut]
        have h0 : (0#usize).val = 0 := rfl
        rw [← hbuf]
        step with real_root_40.spec inst h hl (chunksOf40 chunks.val) chunks 0#usize h1
          (by simp only [h0, Nat.pow_zero, Nat.mul_one, hC]; scalar_tac)
          (by simp only [h0, Nat.pow_zero, Nat.mul_one, hC]; scalar_tac)
          (fun k hk => leaves40 hash chunks.val k hk) (by simpa [hdepth] using hd64)
          as ⟨ root, rest, hroot, _ ⟩
        step with virtual_root_40.spec inst h hl (chunksOf40 chunks.val) root chunks.len depth
          (by simp [hC]) hd64 (by rw [hdepth]) (by simpa using hroot)
          as ⟨ r, hr ⟩
        refine ⟨ r, rfl, ?_ ⟩
        simp only [merkleizeBounded40, chunksOf40_size, ← subtreeAt40_zero_root, hr, hdepth]
        rfl
  | some l =>
    dsimp only
    spec_split
    · rename_i hgt
      simp only [WP.spec_ok]
      have hlt : l.val < chunks.length := by scalar_tac
      simp [hlt]
    · rename_i hle
      have hle' : chunks.length ≤ l.val := by scalar_tac
      have hnot : ¬ (l.val < chunks.length) := by omega
      simp only [hnot, ↓reduceIte]
      step as ⟨ depth, hdepth ⟩
      have hd64 : depth.val ≤ 64 := by
        rw [hdepth]; exact depthFor_le_64 _ (usize_lt l)
      step as ⟨ b, hb ⟩
      spec_split
      · rename_i hempty
        have hzspec := hl.zero_hash_40 depth hd64
        step with hzspec as ⟨ z, hz ⟩
        refine ⟨ z, rfl, ?_ ⟩
        have h0 : chunks.length = 0 := by scalar_tac
        simp only [merkleizeBounded40, chunksOf40_size, hnot, ↓reduceIte, ← subtreeAt40_zero_root]
        rw [hz, hdepth, subtreeAt40_past hash (chunksOf40 chunks.val) (depthFor l.val) 0 (by simp [h0])]
      · rename_i hne
        have h1 : 1 ≤ chunks.length := by scalar_tac
        have hn64 : depthFor chunks.length ≤ 64 :=
          depthFor_le_64 _ (usize_lt chunks.len)
        have hdle : depthFor chunks.length ≤ depth.val := by
          rw [hdepth]; exact depthFor_le_depthFor hle'
        spec_split
        · rename_i hone
          have hone' : chunks.length = 1 := by scalar_tac
          step as ⟨ a, ha ⟩
          have ha_eq : bytes a.val = subtreeAt40 hash (chunksOf40 chunks.val) (depthFor 1) 0 := by
            rw [depthFor_one]
            have hlv := leaves40 hash chunks.val 0 (by scalar_tac)
            rw [List.getElem?_eq_getElem (by scalar_tac), ← ha] at hlv
            simpa using hlv
          step with virtual_root_40.spec inst h hl (chunksOf40 chunks.val) a 1#usize depth
            (by simp [hC, hone']) hd64 (by simp [depthFor_one]) ha_eq as ⟨ r, hr ⟩
          refine ⟨ r, rfl, ?_ ⟩
          simp only [merkleizeBounded40, chunksOf40_size, hnot, ↓reduceIte,
            ← subtreeAt40_zero_root, hr, hdepth]
        · rename_i hnot1
          step as ⟨ buf, hbuf ⟩
          simp only [lift, bind_ok, alloc.vec.Vec.deref_mut]
          have h0 : (0#usize).val = 0 := rfl
          rw [← hbuf]
          step with real_root_40.spec inst h hl (chunksOf40 chunks.val) chunks 0#usize h1
            (by simp only [h0, Nat.pow_zero, Nat.mul_one, hC]; scalar_tac)
            (by simp only [h0, Nat.pow_zero, Nat.mul_one, hC]; scalar_tac)
            (fun k hk => leaves40 hash chunks.val k hk) (by simpa using hn64)
            as ⟨ root, rest, hroot, _ ⟩
          step with virtual_root_40.spec inst h hl (chunksOf40 chunks.val) root chunks.len depth
            (by simp [hC]) hd64 (by simpa using hdle) (by simpa using hroot)
            as ⟨ r, hr ⟩
          refine ⟨ r, rfl, ?_ ⟩
          simp only [merkleizeBounded40, chunksOf40_size, hnot, ↓reduceIte,
            ← subtreeAt40_zero_root, hr, hdepth]

/-! ## `merkleize_progressive_40` -/

include hl in
theorem merkleize_progressive_inner_40.spec (chunks : Slice Node40) (num_leaves : Std.Usize)
    (level : Nat) (hnl : num_leaves.val = 4 ^ level) (hbound : chunks.length < 2 ^ 30) :
    merkle40.merkleize_progressive_inner_40 inst h chunks num_leaves ⦃ r =>
      bytes r.val =
        progressiveRoot (combine40 hash) zeroNode40 (chunks.val.map fun n => bytes n.val) level ⦄ := by
  unfold merkle40.merkleize_progressive_inner_40
  step as ⟨ b, hb ⟩
  spec_split
  · rename_i hempty
    simp only [WP.spec_ok]
    have hnil : chunks.val = [] := by
      have : chunks.val.length = 0 := by scalar_tac
      exact List.eq_nil_of_length_eq_zero this
    rw [hnil]
    unfold progressiveRoot
    simp [bytes_zero_node_40]
  · rename_i hne
    have hpos : 0 < chunks.length := by scalar_tac
    have hne_list : (chunks.val.map fun n => bytes n.val).isEmpty = false := by
      cases hc : chunks.val with
      | nil => simp [Slice.length, hc] at hpos
      | cons _ _ => rfl
    have htake : (if num_leaves < chunks.len then ok num_leaves else ok chunks.len) ⦃ t =>
        t.val = min num_leaves.val chunks.length ∧ t.val ≤ num_leaves.val ∧ t.val ≤ chunks.length ⦄ := by
      spec_split
      · simp only [WP.spec_ok]
        exact ⟨ (Nat.min_eq_left (by scalar_tac)).symm, by scalar_tac, by scalar_tac ⟩
      · simp only [WP.spec_ok]
        exact ⟨ (Nat.min_eq_right (by scalar_tac)).symm, by scalar_tac, by scalar_tac ⟩
    step with htake as ⟨ take, htake_eq, htake_le_nl, htake_le_len ⟩
    step as ⟨ s, hs, hslen ⟩
    have hsv : s.val = chunks.val.take take.val := by
      rw [hs, List.slice, List.drop_zero, Nat.sub_zero]
    step with merkleize_40.spec inst h hl s (some num_leaves) as ⟨ res, hres ⟩
    have hnot_lt : ¬ (num_leaves.val < s.length) := by
      simp only [Slice.length, hsv, List.length_take]; omega
    simp only [hnot_lt, ↓reduceIte] at hres
    rcases hres with ⟨ sub, rfl, hsub ⟩
    simp only [bind_ok]
    have hsub_eq : bytes sub.val =
        subtreeRoot (combine40 hash) (depthFor (4 ^ level))
          (padded zeroNode40 ((chunks.val.map fun n => bytes n.val).take (4 ^ level)).toArray) := by
      simp only [merkleizeBounded40, chunksOf40_size, show ¬ (num_leaves.val < s.val.length) by
        simpa [Slice.length] using hnot_lt, ↓reduceIte, Except.ok.injEq] at hsub
      rw [← hsub, hnl]
      congr 1
      unfold chunksOf40
      rw [hsv, List.map_take, htake_eq, hnl]
      congr 1
      by_cases hle : 4 ^ level ≤ chunks.length
      · rw [Nat.min_eq_left hle]
      · have hle1 : chunks.val.length ≤ chunks.length := le_refl _
        have hle2 : chunks.val.length ≤ 4 ^ level := by simp only [Slice.length] at hle; omega
        rw [Nat.min_eq_right (by omega),
          List.take_of_length_le (by simp),
          List.take_of_length_le (by simp [hle2])]
    have hfin : ∀ rest : Node40,
        bytes rest.val =
          progressiveRoot (combine40 hash) zeroNode40
            ((chunks.val.map fun n => bytes n.val).drop (4 ^ level)) (level + 1) →
        inst.hash_pair_40 h sub rest ⦃ out =>
          bytes out.val =
            progressiveRoot (combine40 hash) zeroNode40
              (chunks.val.map fun n => bytes n.val) level ⦄ := by
      intro rest hrest
      have hp := hl.hash_pair_40
      step with hp as ⟨ out, hout ⟩
      rw [hout, hsub_eq, hrest]
      conv_rhs => unfold progressiveRoot
      simp only [hne_list, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : take = chunks.len
    · simp only [heq, ↓reduceIte, bind_ok]
      apply hfin merkle40.ZERO_NODE_40
      have hge : chunks.length ≤ 4 ^ level := by
        have : take.val = chunks.length := by rw [heq]; rfl
        omega
      have hdrop : ((chunks.val.map fun n => bytes n.val).drop (4 ^ level)) = [] := by
        rw [List.drop_eq_nil_iff]; simpa using hge
      rw [hdrop]
      unfold progressiveRoot
      simp only [List.isEmpty_nil, ↓reduceIte, bytes_zero_node_40]
    · simp only [heq, ↓reduceIte]
      have hlt_nl : num_leaves.val < chunks.length := by
        have : take.val ≠ chunks.length := by scalar_tac
        omega
      have htake_nl : take.val = 4 ^ level := by omega
      have h4lt : 4 ^ level < 2 ^ 30 := by omega
      have hmul_le : num_leaves.val * 4 ≤ 2 ^ 30 := by
        have hstep : 4 ^ level ≤ 4 ^ 14 := by
          by_contra hgt
          have h15 : 4 ^ 15 ≤ 4 ^ level := by
            have : 15 ≤ level := by
              by_contra h14
              have : 4 ^ level ≤ 4 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            exact Nat.pow_le_pow_right (by decide) this
          have : 4 ^ 15 = 2 ^ 30 := by decide
          omega
        have : 4 ^ 14 * 4 = 2 ^ 30 := by decide
        omega
      have hmul_max : num_leaves.val * 4 ≤ UScalar.max .Usize := by
        rcases System.Platform.numBits_eq with h64 | h64 <;>
          simp [UScalar.max, UScalarTy.numBits, h64] <;> omega
      step as ⟨ s1, hs1, hs1len ⟩
      have hs1v : s1.val = chunks.val.drop (4 ^ level) := by
        rw [hs1, htake_nl]
      have hs1_lt : s1.length < chunks.length := by
        have hpos4 : 0 < 4 ^ level := Nat.pow_pos (by decide)
        have h4lt_c : 4 ^ level < chunks.val.length := by
          simp only [Slice.length] at hlt_nl; omega
        simp only [Slice.length, hs1v, List.length_drop]; omega
      step as ⟨ i2, hi2 ⟩
      step with merkleize_progressive_inner_40.spec s1 i2 (level + 1)
        (by rw [hi2, hnl, Nat.pow_succ]) (by omega) as ⟨ rest, hrest ⟩
      apply hfin rest
      rw [hrest, hs1v, List.map_drop]
termination_by chunks.length
decreasing_by exact hs1_lt

include hl in
/-- **`merkleize_progressive_40` refines `merkleizeProgressive40` (EIP-7916).** -/
theorem merkleize_progressive_40.spec (chunks : Slice Node40) (hbound : chunks.length < 2 ^ 30) :
    merkle40.merkleize_progressive_40 inst h chunks ⦃ r =>
      bytes r.val = merkleizeProgressive40 hash (chunks.val.map fun n => bytes n.val) ⦄ := by
  unfold merkle40.merkleize_progressive_40 merkleizeProgressive40
  exact merkleize_progressive_inner_40.spec inst h hl chunks 1#usize 0 rfl hbound

/-! ## `lift_chunk_32_to_40`, `length_word_40`, `selector_word_40`, `active_fields_word_40` -/

private theorem lift_chunk_32_to_40_loop.spec (chunk32 : Array Std.U8 32#usize) (out : Node40)
    (i : Std.Usize) (hi : i.val ≤ 32)
    (hpre : ∀ j < i.val, out.val[j]? = chunk32.val[j]?)
    (hpost : ∀ j, i.val ≤ j → j < 40 → out.val[j]? = some 0#u8) :
    merkle40.lift_chunk_32_to_40_loop chunk32 out i ⦃ r =>
      (∀ j < 32, r.val[j]? = chunk32.val[j]?) ∧
      (∀ j, 32 ≤ j → j < 40 → r.val[j]? = some 0#u8) ⦄ := by
  unfold merkle40.lift_chunk_32_to_40_loop
  spec_split
  · rename_i hlt
    step as ⟨ b, hb ⟩
    step as ⟨ out1, hout1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply lift_chunk_32_to_40_loop.spec chunk32 out1 i1 (by scalar_tac)
    · intro j hj
      rw [hout1, Array.set_val_eq]
      by_cases hji : j = i.val
      · subst hji
        rw [List.getElem?_set_self (by scalar_tac), hb, List.getElem?_eq_getElem (by scalar_tac)]
      · rw [List.getElem?_set_ne (Ne.symm hji)]
        exact hpre j (by omega)
    · intro j hj1 hj2
      rw [hout1, Array.set_val_eq, List.getElem?_set_ne (by omega)]
      exact hpost j (by omega) hj2
  · simp only [WP.spec_ok]
    have h32 : i.val = 32 := by scalar_tac
    rw [h32] at hpre hpost
    exact ⟨ hpre, hpost ⟩
termination_by 32 - i.val
decreasing_by scalar_decr_tac

private theorem array_replicate_add_u8 (a b : Nat) (x : UInt8) :
    _root_.Array.replicate a x ++ _root_.Array.replicate b x = _root_.Array.replicate (a + b) x := by
  apply _root_.Array.ext
  · simp
  · intro i h1 h2
    simp

private theorem repeat40_getElem? (j : Nat) (hj : j < 40) :
    (Array.repeat 40#usize 0#u8).val[j]? = some 0#u8 := by
  rw [Array.repeat_val, List.getElem?_replicate]
  simpa using hj

private theorem bytes_eq_append_zeros {n : Nat} (r : Node40) (p : List Std.U8)
    (hp : p.length = n) (hn : n ≤ 40)
    (hpre : ∀ j < n, r.val[j]? = p[j]?)
    (hpost : ∀ j, n ≤ j → j < 40 → r.val[j]? = some 0#u8) :
    bytes r.val = bytes p ++ _root_.Array.replicate (40 - n) 0 := by
  have hval : r.val = p ++ List.replicate (40 - n) 0#u8 := by
    apply List.ext_getElem?
    intro j
    by_cases h1 : j < n
    · rw [hpre j h1, List.getElem?_append_left (by omega)]
    · by_cases h2 : j < 40
      · rw [hpost j (by omega) h2, List.getElem?_append_right (by omega),
          List.getElem?_replicate]
        simp [show j - p.length < 40 - n by omega]
      · rw [List.getElem?_eq_none (by scalar_tac),
          List.getElem?_eq_none (by simp [hp]; omega)]
  rw [hval, Libssz.Proofs.bytes_append]
  congr 1
  simp [bytes, Libssz.Proofs.byte]

@[step]
theorem lift_chunk_32_to_40.spec (chunk32 : Array Std.U8 32#usize) :
    merkle40.lift_chunk_32_to_40 chunk32 ⦃ r => bytes r.val = lift40 (bytes chunk32.val) ⦄ := by
  unfold merkle40.lift_chunk_32_to_40
  step with lift_chunk_32_to_40_loop.spec chunk32 (Array.repeat 40#usize 0#u8) 0#usize (by decide)
    (fun j hj => by scalar_tac) (fun j _ hj => repeat40_getElem? j hj) as ⟨ r, hpre, hpost ⟩
  exact bytes_eq_append_zeros r chunk32.val (by scalar_tac) (by decide) hpre hpost

private theorem length_word_40_loop.spec (node : Node40) (le : Array Std.U8 8#usize) (i : Std.Usize)
    (hi : i.val ≤ 8)
    (hpre : ∀ j < i.val, node.val[j]? = le.val[j]?)
    (hpost : ∀ j, i.val ≤ j → j < 40 → node.val[j]? = some 0#u8) :
    merkle40.length_word_40_loop node le i ⦃ r =>
      (∀ j < 8, r.val[j]? = le.val[j]?) ∧
      (∀ j, 8 ≤ j → j < 40 → r.val[j]? = some 0#u8) ⦄ := by
  unfold merkle40.length_word_40_loop
  spec_split
  · rename_i hlt
    step as ⟨ b, hb ⟩
    step as ⟨ node1, hnode1 ⟩
    step as ⟨ i1, hi1 ⟩
    apply length_word_40_loop.spec node1 le i1 (by scalar_tac)
    · intro j hj
      rw [hnode1, Array.set_val_eq]
      by_cases hji : j = i.val
      · subst hji
        rw [List.getElem?_set_self (by scalar_tac), hb, List.getElem?_eq_getElem (by scalar_tac)]
      · rw [List.getElem?_set_ne (Ne.symm hji)]
        exact hpre j (by omega)
    · intro j hj1 hj2
      rw [hnode1, Array.set_val_eq, List.getElem?_set_ne (by omega)]
      exact hpost j (by omega) hj2
  · simp only [WP.spec_ok]
    have h8 : i.val = 8 := by scalar_tac
    rw [h8] at hpre hpost
    exact ⟨ hpre, hpost ⟩
termination_by 8 - i.val
decreasing_by scalar_decr_tac

@[step]
theorem length_word_40.spec (length : Std.Usize) :
    merkle40.length_word_40 length ⦃ r => bytes r.val = lengthWord40 length.val ⦄ := by
  unfold merkle40.length_word_40
  simp only [lift, bind_ok]
  let le := core.num.U64.to_le_bytes (UScalar.cast .U64 length)
  step with length_word_40_loop.spec (Array.repeat 40#usize 0#u8) le 0#usize (by decide)
    (fun j hj => by scalar_tac) (fun j _ hj => repeat40_getElem? j hj) as ⟨ r, hpre, hpost ⟩
  have hcast : (UScalar.cast .U64 length).val = length.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := usize_lt length; simp [UScalarTy.numBits]; omega)
  have hle_bytes : bytes le.val = uintBytes 8 length.val := by
    dsimp only [le]
    rw [U64.bytes_to_le, hcast]
  have hlt256 : length.val < 256 ^ 8 := by
    have h64 := usize_lt length
    have heq : (2 : Nat) ^ 64 = 256 ^ 8 := by decide
    omega
  have hrw : lengthWord40 length.val = uintBytes 8 length.val ++ _root_.Array.replicate 32 0 := by
    unfold lengthWord40 lengthWord lift40
    rw [show bytesPerChunk = 8 + 24 from rfl,
      uintBytes_add_zeros 8 24 _ hlt256,
      Array.append_assoc, array_replicate_add_u8]
  rw [hrw, ← hle_bytes]
  have hlen_le : le.val.length = 8 := by simp [le]
  have hres := bytes_eq_append_zeros r le.val hlen_le (by decide) hpre hpost
  simpa using hres

include hl in
theorem mix_in_length_40.spec (root : Node40) (length : Std.Usize) :
    merkle40.mix_in_length_40 inst h root length ⦃ r =>
      bytes r.val = mixIn40 hash (bytes root.val) (lengthWord40 length.val) ⦄ := by
  unfold merkle40.mix_in_length_40
  step as ⟨ w, hw ⟩
  have hp := hl.hash_pair_40
  step with hp as ⟨ r, hr ⟩
  rw [hr, hw]; rfl

@[step]
theorem selector_word_40.spec (selector : Std.U8) :
    merkle40.selector_word_40 selector ⦃ res =>
      if selector.val = 0 ∨ 127 < selector.val then res = .Err .InvalidSelector
      else ∃ w, res = .Ok w ∧ selectorWord40 selector.val = .ok (bytes w.val) ⦄ := by
  unfold merkle40.selector_word_40
  spec_split
  · rename_i h0
    simp only [WP.spec_ok]
    simp
  · rename_i hne0
    spec_split
    · rename_i hgt
      simp only [WP.spec_ok]
      have hgt' : 127 < selector.val := by scalar_tac
      rw [ite_eq_left (Or.inr hgt')]
      trivial
    · rename_i hle
      have hvalid : ¬ (selector.val = 0 ∨ 127 < selector.val) := by scalar_tac
      step as ⟨ n1, hn1 ⟩
      rw [ite_eq_right hvalid]
      refine ⟨ n1, rfl, ?_ ⟩
      have hchk : checkSelector selector.val = .ok () := by
        unfold checkSelector minSelector maxSelector
        have h1 : ¬ (selector.val < 1) := by scalar_tac
        have h2 : ¬ (selector.val > 127) := by scalar_tac
        simp [h1, h2]
      simp only [selectorWord40, hchk, lengthWord40, lengthWord, lift40]
      apply congrArg Except.ok
      have hrw : uintBytes bytesPerChunk selector.val ++ _root_.Array.replicate 8 0 =
          bytes [selector] ++ _root_.Array.replicate 39 0 := by
        rw [show bytesPerChunk = 1 + 31 from rfl,
          uintBytes_add_zeros 1 31 _ (by scalar_tac),
          uintBytes_succ, uintBytes_zero, Array.append_assoc, Array.append_empty,
          array_replicate_add_u8]
        congr 1
        simp only [bytes, Libssz.Proofs.byte, List.map_cons, List.map_nil,
          Nat.mod_eq_of_lt (show selector.val < 256 by scalar_tac)]
        have e : (selector.val : Nat) = (UInt8.ofBitVec selector.bv).toNat := rfl
        rw [e, UInt8.ofNat_toNat]
      rw [hrw]
      symm
      apply bytes_eq_append_zeros (n := 1) n1 [selector] rfl (by decide)
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        rw [hn1, Array.set_val_eq, show (0#usize).val = 0 from rfl,
          List.getElem?_set_self (by scalar_tac)]; rfl
      · intro j hj1 hj2
        rw [hn1, Array.set_val_eq, List.getElem?_set_ne (by scalar_tac)]
        exact repeat40_getElem? j hj2

include hl in
theorem mix_in_selector_40.spec (root : Node40) (selector : Std.U8) :
    merkle40.mix_in_selector_40 inst h root selector ⦃ res =>
      if selector.val = 0 ∨ 127 < selector.val then res = .Err .InvalidSelector
      else ∃ r, res = .Ok r ∧
        ∃ w, selectorWord40 selector.val = .ok w ∧
          bytes r.val = mixIn40 hash (bytes root.val) w ⦄ := by
  unfold merkle40.mix_in_selector_40
  step as ⟨ sw, hsw ⟩
  by_cases hbad : selector.val = 0 ∨ 127 < selector.val
  · simp only [hbad, ↓reduceIte] at hsw ⊢
    rw [hsw]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
  · simp only [hbad, ↓reduceIte] at hsw ⊢
    rcases hsw with ⟨ w, rfl, hw ⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hp := hl.hash_pair_40
    step with hp as ⟨ r, hr ⟩
    exact ⟨ r, rfl, bytes w.val, hw, hr ⟩

end Tree

end Libssz.Merkle
