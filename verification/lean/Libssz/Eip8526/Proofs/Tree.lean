module
public import Libssz.Eip8526.Proofs.Pair
public import Libssz.Eip8526.Proofs.Zero
public import EthLib.Serialization.Proofs.Ssz.Merkle.Merkleize
public import Mathlib.Data.Nat.Log
@[expose] public section

/-!
# The 40-byte trees: `merkleize_40` and `merkleize_in_place_40`

`merkleize_40` and `merkleize_in_place_40` return the root given by EthLib's
`merkleizeBounded40`, with or without a limit, and the same error when the chunks exceed the
limit.

The code and the specification traverse the tree in opposite directions. EthLib defines it
top-down (`subtreeAt40`: a subtree is the `combine40` of its two halves). `merkle8526` computes it
bottom-up: one level per iteration, written over the previous one (`real_root`), and then the
levels that only have zeros on the right (`virtual_root`). The invariant linking them: after `l`
iterations, node `k` is `subtreeAt40 C l (k * 2^l)`.

The compression enters only through `shake256_pair_40.spec`: `combine40` is never unfolded.
-/

open Aeneas Aeneas.Std Result
open libssz_eip8526
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Eip8526

/-! ## Arithmetic -/

/-- No `usize` exceeds `2^64`. -/
theorem usize_lt (x : Std.Usize) : x.val < 2 ^ 64 := by
  have h := x.hBounds
  rcases System.Platform.numBits_eq with h64 | h64 <;>
    simp only [UScalarTy.numBits, h64] at h <;> omega

/-- The tree depth required by a `usize` fits in the zero table. -/
theorem depthFor_le_64 (n : Nat) (h : n < 2 ^ 64) : depthFor n ≤ 64 :=
  depthFor_le_of_le_two_pow (Nat.le_of_lt h)

/-- With two or more leaves, `depthFor` is `log₂ (n - 1) + 1`. -/
theorem depthFor_eq_log (n : Nat) (h : 2 ≤ n) : depthFor n = Nat.log 2 (n - 1) + 1 := by
  apply Nat.le_antisymm
  · apply depthFor_le_of_le_two_pow
    have := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n - 1)
    omega
  · have hle := le_two_pow_depthFor n
    have hpow := Nat.pow_log_le_self 2 (x := n - 1) (by omega)
    by_contra hlt
    have : 2 ^ depthFor n ≤ 2 ^ Nat.log 2 (n - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- For two or more leaves, the tree has one more level than that of the half (rounded up). -/
theorem depthFor_half (n : Nat) (h : 2 ≤ n) : depthFor n = depthFor ((n + 1) / 2) + 1 := by
  rw [depthFor, ite_eq_right (by omega)]

theorem depthFor_one : depthFor 1 = 0 := by rw [depthFor]; simp

theorem depthFor_zero : depthFor 0 = 0 := by rw [depthFor]; simp

/-- `⌈n / d⌉`, written as the code avoids writing it. -/
theorem ceilDiv_eq (n d : Nat) (hd : 0 < d) :
    (n + d - 1) / d = if n % d = 0 then n / d else n / d + 1 := by
  have h := Nat.div_add_mod n d
  have hr := Nat.mod_lt n hd
  split
  · rename_i h0
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.succ_mul, Nat.mul_comm]; omega
  · rename_i h0
    apply Nat.div_eq_of_lt_le
    · rw [Nat.succ_mul, Nat.mul_comm]; omega
    · rw [Nat.succ_mul, Nat.succ_mul, Nat.mul_comm]; omega

/-- **`ceil_div` is `⌈n / d⌉`**, without overflow. -/
@[step]
theorem merkle8526.ceil_div.spec (n d : Std.Usize) (hd : 0 < d.val) :
    merkle8526.ceil_div n d ⦃ r => r.val = (n.val + d.val - 1) / d.val ⦄ := by
  unfold merkle8526.ceil_div
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok]
  rw [ceilDiv_eq _ _ hd]
  split
  · rename_i h0
    have h0' : n.val % d.val = 0 := by simpa using h0
    step as ⟨ q, hq ⟩
    simp [h0', hq]
  · rename_i h0
    have h0' : n.val % d.val ≠ 0 := by simpa using h0
    step as ⟨ q, hq ⟩
    have hd2 : 2 ≤ d.val := by
      rcases Nat.lt_or_ge d.val 2 with h | h
      · have : d.val = 1 := by omega
        rw [this, Nat.mod_one] at h0'; exact absurd rfl h0'
      · exact h
    have hqle : q.val ≤ n.val / 2 := by
      rw [hq]; exact Nat.div_le_div_left hd2 (by decide)
    step as ⟨ r, hr ⟩
    simp [h0', hr, hq]

/-- **`ceil_log2_40` is `depthFor`.** -/
@[step]
theorem merkle8526.ceil_log2_40.spec (count : Std.Usize) :
    merkle8526.ceil_log2_40 count ⦃ d => d.val = depthFor count.val ⦄ := by
  unfold merkle8526.ceil_log2_40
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

/-- **`capacity`**: the limit, or the number of chunks without one; `ChunkCountExceedsLimit`
when the chunks do not fit. -/
@[step]
theorem merkle8526.capacity.spec (len : Std.Usize) (limit : Option Std.Usize) :
    merkle8526.capacity len limit ⦃ r =>
      r = match limit with
        | none => .Ok len
        | some l => if l.val < len.val then .Err .ChunkCountExceedsLimit else .Ok l ⦄ := by
  unfold merkle8526.capacity
  rcases limit with _ | l
  · simp
  · by_cases h : len > l
    · have h' : l.val < len.val := by scalar_tac
      simp [h, h']
    · have h' : ¬ l.val < len.val := by scalar_tac
      simp [h, h']

/-! ## Allocation and copies -/

/-- **`try_vec_with_capacity`** gives an empty vector (allocation never fails in the model). -/
@[step]
theorem merkle8526.try_vec_with_capacity.spec (T : Type) (cap : Std.Usize) :
    merkle8526.try_vec_with_capacity T cap ⦃ r => r = .Ok (alloc.vec.Vec.new T) ⦄ := by
  unfold merkle8526.try_vec_with_capacity
  simp [alloc.vec.Vec.try_reserve_exact]

theorem try_clone_nodes_loop.spec (nodes : Slice Node) (out : alloc.vec.Vec Node)
    (i : Std.Usize) (hi : i.val ≤ nodes.length) (hout : out.val = nodes.val.take i.val) :
    merkle8526.try_clone_nodes_loop nodes out i ⦃ r => r.val = nodes.val ⦄ := by
  unfold merkle8526.try_clone_nodes_loop
  dsimp only
  spec_split
  · rename_i hlt
    step as ⟨ a, ha ⟩
    have hol : out.val.length < Usize.max := by
      rw [hout]; simp only [List.length_take]; scalar_tac
    step with alloc.vec.Vec.push_spec out a hol as ⟨ out1, hout1 ⟩
    step as ⟨ i2, hi2 ⟩
    apply try_clone_nodes_loop.spec nodes out1 i2 (by scalar_tac)
    rw [hout1, hout, hi2]
    have hil : i.val < nodes.val.length := by scalar_tac
    rw [List.take_add_one, List.getElem?_eq_getElem hil, ha]
    simp
  · simp only [WP.spec_ok]
    rename_i hge
    have : nodes.val.length ≤ i.val := by scalar_tac
    rw [hout, List.take_of_length_le this]
termination_by nodes.length - i.val
decreasing_by scalar_decr_tac

/-- **`try_clone_nodes`**: a copy of the nodes. -/
@[step]
theorem merkle8526.try_clone_nodes.spec (nodes : Slice Node) :
    merkle8526.try_clone_nodes nodes ⦃ r => ∃ v, r = .Ok v ∧ v.val = nodes.val ⦄ := by
  unfold merkle8526.try_clone_nodes
  step as ⟨ r, hr ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with try_clone_nodes_loop.spec nodes (alloc.vec.Vec.new Node) 0#usize (by simp)
    (by simp [alloc.vec.Vec.new]) as ⟨ out, hout ⟩
  exact ⟨ out, rfl, hout ⟩

/-! ## The zero table, in the code -/

theorem bytes_zero_hashes40 (k : Nat) (hk : k < 65) (a : Node)
    (ha : a = merkle8526.ZERO_HASHES_40.val[k]'(by simp; omega)) :
    bytes a.val = zeroRoot Eip8526.combine40 Eip8526.zeroChunk40 k := by
  rw [← zeroRow40_eq k (by omega), zeroRow40, ha, getElem!_pos]

/-! ## The compression -/

/-- **`hash_pair` is `combine40`** (the reference path: `shake256_pair_40`). -/
@[step]
theorem merkle8526.hash_pair.spec (a b : Node) :
    merkle8526.hash_pair a b ⦃ r =>
      bytes r.val = Eip8526.combine40 (bytes a.val) (bytes b.val) ⦄ := by
  unfold merkle8526.hash_pair
  exact shake256_pair_40.spec a b

/-! ## EthLib's subtrees -/

theorem subtreeAt40_past (C : Array Bytes) (depth start : Nat) (past : C.size ≤ start) :
    Eip8526.subtreeAt40 C depth start = zeroRoot Eip8526.combine40 Eip8526.zeroChunk40 depth := by
  unfold Eip8526.subtreeAt40
  simp only [past, ↓reduceDIte, Eip8526.zeroSubtree40_eq]

theorem subtreeAt40_leaf (C : Array Bytes) (start : Nat) :
    Eip8526.subtreeAt40 C 0 start = C[start]?.getD Eip8526.zeroChunk40 := by
  by_cases past : C.size ≤ start
  · rw [subtreeAt40_past C 0 start past, Array.getElem?_eq_none past]
    rfl
  · unfold Eip8526.subtreeAt40
    simp only [past, ↓reduceDIte, Array.getElem?_eq_getElem (Nat.lt_of_not_le past),
      Option.getD_some]

/-- A subtree is its two halves combined. -/
theorem subtreeAt40_split (C : Array Bytes) (depth start : Nat) :
    Eip8526.subtreeAt40 C (depth + 1) start =
      Eip8526.combine40 (Eip8526.subtreeAt40 C depth start)
        (Eip8526.subtreeAt40 C depth (start + 2 ^ depth)) := by
  by_cases past : C.size ≤ start
  · rw [subtreeAt40_past C _ _ past, subtreeAt40_past C _ _ past,
      subtreeAt40_past C _ _ (Nat.le_add_right_of_le past), zeroRoot_succ]
  · conv_lhs => unfold Eip8526.subtreeAt40
    simp only [past, ↓reduceDIte]

/-! ## One tree level -/

/-- Parent `k` of a layer: the `combine40` of nodes `2k` and `2k + 1`. If the layer has an odd
number of nodes, the last one has no sibling and `zero` takes its place. -/
def parentOf40 (src : List Node) (zero : Node) (k : Nat) : Bytes :=
  Eip8526.combine40 (bytes (src[2 * k]?.getD zero).val) (bytes (src[2 * k + 1]?.getD zero).val)

theorem parentOf40_eq (src : List Node) (zero : Node) (k : Nat) (a b : Node)
    (ha : src[2 * k]? = some a) (hb : src[2 * k + 1]?.getD zero = b) :
    parentOf40 src zero k = Eip8526.combine40 (bytes a.val) (bytes b.val) := by
  simp [parentOf40, ha, hb]

theorem getElem?_of_eq {α : Type} (l : List α) (i j : Nat) (h : i < l.length) (a : α)
    (ha : a = l[i]) (hij : i = j) : l[j]? = some a := by
  subst hij ha
  exact List.getElem?_eq_getElem h

/-- What one layer leaves: the first `⌈|src| / 2⌉` slots are the parents (`parentOf40`), and the
rest is unchanged. -/
abbrev LayerPost40 (src : List Node) (zero : Node) (out r : Slice Node) : Prop :=
  r.length = out.length ∧
  (∀ j, j < (src.length / 2 + src.length % 2) →
    (r.val[j]?.map fun n => bytes n.val) = some (parentOf40 src zero j)) ∧
  (∀ j, (src.length / 2 + src.length % 2) ≤ j → r.val[j]? = out.val[j]?)

/-- The loop of `layer_in_place`. What has not been read yet, from `k` on, is still the layer
below (`src`): parent `k` is written to `nodes[k]` and `nodes[2k]` and `nodes[2k + 1]` are read,
with `k ≤ 2k`. -/
theorem layer_in_place_loop.spec (nodes : Slice Node) (zero : Node) (pairs k : Std.Usize)
    (src : List Node) (hlen : nodes.length = src.length)
    (hsrc : ∀ j, k.val ≤ j → nodes.val[j]? = src[j]?)
    (hpairs : pairs.val = src.length / 2) (hk : k.val ≤ pairs.val) :
    merkle8526.layer_in_place_loop nodes pairs k ⦃ r =>
      r.length = nodes.length ∧
      (∀ j, k.val ≤ j → j < pairs.val →
        (r.val[j]?.map fun n => bytes n.val) = some (parentOf40 src zero j)) ∧
      (∀ j, j < k.val ∨ pairs.val ≤ j → r.val[j]? = nodes.val[j]?) ⦄ := by
  unfold merkle8526.layer_in_place_loop
  spec_split
  · step as ⟨ i, hi ⟩
    step as ⟨ a, ha ⟩
    step as ⟨ i1, hi1 ⟩
    step as ⟨ a1, ha1 ⟩
    step with shake256_pair_40.spec as ⟨ parent, hparent ⟩
    step as ⟨ s, hs ⟩
    step as ⟨ k1, hk1 ⟩
    have hsl : s.length = nodes.length := by
      rw [hs]; simp only [Slice.length, Slice.set_val_eq, List.length_set]
    apply WP.spec_mono (layer_in_place_loop.spec s zero pairs k1 src (by rw [hsl, hlen])
      (by
        intro j hj
        rw [hs, Slice.set_val_eq, List.getElem?_set_ne (by scalar_tac)]
        exact hsrc j (by scalar_tac))
      hpairs (by scalar_tac))
    intro r ⟨ hl, hpar, hrest ⟩
    refine ⟨ by rw [hl, hsl], ?_, ?_ ⟩
    · intro j hj1 hj2
      by_cases hjk : j = k.val
      · subst hjk
        rw [hrest k.val (Or.inl (by scalar_tac)), hs, Slice.set_val_eq,
          List.getElem?_set_self (by scalar_tac)]
        simp only [Option.map_some, hparent]
        rw [parentOf40_eq _ zero k.val a a1]
        · rw [← hsrc (2 * k.val) (by omega)]
          exact getElem?_of_eq _ i.val _ (by scalar_tac) a ha (by scalar_tac)
        · rw [← hsrc (2 * k.val + 1) (by omega),
            getElem?_of_eq _ i1.val _ (by scalar_tac) a1 ha1 (by scalar_tac)]
          rfl
      · exact hpar j (by scalar_tac) hj2
    · intro j hj
      rw [hrest j (by scalar_tac), hs, Slice.set_val_eq, List.getElem?_set_ne (by scalar_tac)]
  · simp only [WP.spec_ok]
    exact ⟨ by trivial, fun j h1 h2 => by scalar_tac, fun j _ => by trivial ⟩
termination_by pairs.val - k.val
decreasing_by scalar_decr_tac

/-- **`layer_in_place`**: one level of the tree over the start of `nodes`. -/
@[step]
theorem merkle8526.layer_in_place.spec (nodes : Slice Node) (zero : Node) :
    merkle8526.layer_in_place nodes zero ⦃ r => LayerPost40 nodes.val zero nodes r ⦄ := by
  unfold merkle8526.layer_in_place
  step as ⟨ pairs, hpairs ⟩
  step with layer_in_place_loop.spec nodes zero pairs 0#usize nodes.val rfl
    (fun j _ => rfl) (by scalar_tac) (by scalar_tac) as ⟨ n1, hl1, hpar1, hrest1 ⟩
  step as ⟨ i2, hi2 ⟩
  spec_split
  · rename_i hone
    have hone' : i2.val = 1 := by rw [hone]; rfl
    step as ⟨ i3, hi3 ⟩
    step as ⟨ a, ha ⟩
    step with shake256_pair_40.spec as ⟨ parent, hparent ⟩
    step as ⟨ r, hr ⟩
    refine ⟨ ?_, ?_, ?_ ⟩
    · rw [hr]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl1
    · intro j hj
      by_cases hjk : j = pairs.val
      · subst hjk
        rw [hr, Slice.set_val_eq, List.getElem?_set_self (by scalar_tac)]
        simp only [Option.map_some, hparent]
        rw [parentOf40_eq _ zero pairs.val a zero]
        · rw [← hrest1 (2 * pairs.val) (Or.inr (by scalar_tac))]
          exact getElem?_of_eq _ i3.val _ (by scalar_tac) a ha (by scalar_tac)
        · rw [List.getElem?_eq_none (by scalar_tac)]
          rfl
      · rw [hr, Slice.set_val_eq, List.getElem?_set_ne (Ne.symm hjk)]
        exact hpar1 j (Nat.zero_le _) (by scalar_tac)
    · intro j hj
      rw [hr, Slice.set_val_eq, List.getElem?_set_ne (by scalar_tac)]
      exact hrest1 j (Or.inr (by scalar_tac))
  · simp only [WP.spec_ok]
    refine ⟨ hl1, ?_, ?_ ⟩
    · intro j hj
      exact hpar1 j (Nat.zero_le _) (by scalar_tac)
    · intro j hj
      exact hrest1 j (Or.inr (by scalar_tac))

/-- **A parent at level `l + 1`.** If the nodes of `src` are the specification's subtrees of
height `l`, parent `j` computed by a layer is the subtree of height `l + 1`. If the last node has
no sibling, `zero` takes its place, the root of the zero tree of height `l`: that is what the
specification puts at a position past the data. -/
theorem parentOf40_subtreeAt40 (C : Array Bytes) (l : Nat) (src : List Node) (zero : Node)
    (hsrc : ∀ k < src.length,
      (src[k]?.map fun n => bytes n.val) = some (Eip8526.subtreeAt40 C l (k * 2 ^ l)))
    (hcov : C.size ≤ src.length * 2 ^ l)
    (hzero : bytes zero.val = zeroRoot Eip8526.combine40 Eip8526.zeroChunk40 l)
    (j : Nat) (hj : 2 * j < src.length) :
    parentOf40 src zero j = Eip8526.subtreeAt40 C (l + 1) (j * 2 ^ (l + 1)) := by
  rw [subtreeAt40_split]
  unfold parentOf40
  have hidx1 : j * 2 ^ (l + 1) = 2 * j * 2 ^ l := by rw [Nat.pow_succ]; ring
  have hidx2 : 2 * j * 2 ^ l + 2 ^ l = (2 * j + 1) * 2 ^ l := by ring
  rw [hidx1, hidx2]
  congr 1
  · have h1 := hsrc (2 * j) hj
    rw [List.getElem?_eq_getElem hj] at h1 ⊢
    simpa using h1
  · by_cases h2 : 2 * j + 1 < src.length
    · have h1 := hsrc (2 * j + 1) h2
      rw [List.getElem?_eq_getElem h2] at h1 ⊢
      simpa using h1
    · rw [List.getElem?_eq_none (by omega), Option.getD_none, hzero,
        subtreeAt40_past _ _ _ (by
          calc C.size ≤ src.length * 2 ^ l := hcov
            _ ≤ (2 * j + 1) * 2 ^ l := Nat.mul_le_mul_right _ (by omega))]

/-! ## `real_root`: bottom-up -/

/-- The loop of `real_root`. The first `len` nodes are the subtrees of height `level` that
cover the data `C`: `len = ⌈|C| / 2^level⌉`. Each iteration hashes one level in place; at the
end one node remains, the root of the subtree of height `level + depthFor len`. -/
theorem real_root_loop.spec (C : Array Bytes) (nodes : Slice Node) (len level : Std.Usize)
    (hlen : 1 ≤ len.val) (hlenN : len.val ≤ nodes.length)
    (hcov1 : (len.val - 1) * 2 ^ level.val < C.size)
    (hcov2 : C.size ≤ len.val * 2 ^ level.val)
    (hnodes : ∀ k < len.val, (nodes.val[k]?.map fun n => bytes n.val) =
      some (Eip8526.subtreeAt40 C level.val (k * 2 ^ level.val)))
    (hdepth : level.val + depthFor len.val ≤ 64) :
    merkle8526.real_root_loop nodes len level ⦃ r =>
      r.length = nodes.length ∧
      (r.val[0]?.map fun n => bytes n.val) =
        some (Eip8526.subtreeAt40 C (level.val + depthFor len.val) 0) ⦄ := by
  unfold merkle8526.real_root_loop
  spec_split
  · rename_i hgt
    have h2 : 2 ≤ len.val := by scalar_tac
    have hd := depthFor_half len.val h2
    have hlev : level.val < 64 := by omega
    step as ⟨ a, ha ⟩
    have hza : bytes a.val = zeroRoot Eip8526.combine40 Eip8526.zeroChunk40 level.val :=
      bytes_zero_hashes40 level.val (by omega) a ha
    step as ⟨ s, back, hs, hslen, hback ⟩
    have hsk : ∀ k < len.val, s.val[k]? = nodes.val[k]? := by
      intro k hk
      rw [hs, List.slice, List.drop_zero, List.getElem?_take]
      simp [hk]
    step as ⟨ s1, hs1len, hs1par, hs1rest ⟩
    step as ⟨ len1, hlen1 ⟩
    step as ⟨ level1, hlevel1 ⟩
    have hl1 : len1.val = (len.val + 1) / 2 := by rw [hlen1]; omega
    have hb := hback s1
    have hbl : (back s1).length = nodes.length := by
      simp only [Slice.length, hb, List.length_setSlice!]
    have hbk : ∀ k < len.val, (back s1).val[k]? = s1.val[k]? := by
      intro k hk
      rw [hb, List.setSlice!_getElem?_middle _ _ _ _ ⟨ by omega, by scalar_tac, by scalar_tac ⟩]
      simp
    have hpow : 2 ^ level1.val = 2 * 2 ^ level.val := by rw [hlevel1, Nat.pow_succ]; ring
    apply WP.spec_mono (real_root_loop.spec C (back s1) len1 level1 (by omega)
      (by rw [hbl]; omega)
      (by
        rw [hpow]
        calc (len1.val - 1) * (2 * 2 ^ level.val) = (2 * (len1.val - 1)) * 2 ^ level.val := by
              ring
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
        have hk' : k < s.val.length / 2 + s.val.length % 2 := by
          have : s.val.length = len.val := hslen
          rw [this]; omega
        rw [hs1par k hk', hlevel1]
        have hsl' : s.val.length = len.val := hslen
        exact congrArg some (parentOf40_subtreeAt40 C level.val s.val a
          (fun m hm => by
            rw [hsk m (by omega)]
            exact hnodes m (by omega))
          (by rw [hsl']; exact hcov2) hza k (by rw [hsl']; omega)))
      (by rw [hlevel1, hl1]; omega))
    intro r ⟨ hrl, hr0 ⟩
    refine ⟨ by rw [hrl, hbl], ?_ ⟩
    have heq : level1.val + depthFor len1.val = level.val + depthFor len.val := by
      rw [hlevel1, hl1, hd]; omega
    rw [hr0, heq]
  · simp only [WP.spec_ok]
    rename_i hle
    have h1 : len.val = 1 := by scalar_tac
    refine ⟨ by trivial, ?_ ⟩
    rw [h1, depthFor_one, Nat.add_zero]
    have := hnodes 0 (by omega)
    simpa using this
termination_by len.val
decreasing_by scalar_decr_tac

/-- **`real_root`**: the root of the smallest subtree that covers the data. -/
@[step]
theorem merkle8526.real_root.spec (C : Array Bytes) (nodes : Slice Node) (level : Std.Usize)
    (hlen : 1 ≤ nodes.length)
    (hcov1 : (nodes.length - 1) * 2 ^ level.val < C.size)
    (hcov2 : C.size ≤ nodes.length * 2 ^ level.val)
    (hnodes : ∀ k < nodes.length, (nodes.val[k]?.map fun n => bytes n.val) =
      some (Eip8526.subtreeAt40 C level.val (k * 2 ^ level.val)))
    (hdepth : level.val + depthFor nodes.length ≤ 64) :
    merkle8526.real_root nodes level ⦃ root rest =>
      bytes root.val = Eip8526.subtreeAt40 C (level.val + depthFor nodes.length) 0 ∧
      rest.length = nodes.length ⦄ := by
  unfold merkle8526.real_root
  step with real_root_loop.spec C nodes nodes.len level (by scalar_tac)
    (by scalar_tac) (by simpa using hcov1) (by simpa using hcov2)
    (by intro k hk; exact hnodes k (by scalar_tac)) (by simpa using hdepth)
    as ⟨ n1, hn1l, hn10 ⟩
  step as ⟨ a, ha ⟩
  refine ⟨ ?_, hn1l ⟩
  rw [List.getElem?_eq_getElem (by scalar_tac), ← ha] at hn10
  simpa using hn10

/-- The loop of `virtual_root`: each iteration goes up one level, with the zero tree of that
level as the right sibling. -/
theorem virtual_root_loop.spec (C : Array Bytes) (root : Node) (depth level : Std.Usize)
    (hdepth : depth.val ≤ 64) (hcov : C.size ≤ 2 ^ level.val)
    (hroot : bytes root.val = Eip8526.subtreeAt40 C level.val 0) (hle : level.val ≤ depth.val) :
    merkle8526.virtual_root_loop depth root level ⦃ r =>
      bytes r.val = Eip8526.subtreeAt40 C depth.val 0 ⦄ := by
  unfold merkle8526.virtual_root_loop
  spec_split
  · rename_i hlt
    step as ⟨ a, ha ⟩
    have hza := bytes_zero_hashes40 level.val (by scalar_tac) a ha
    step as ⟨ root1, hroot1 ⟩
    step as ⟨ level1, hlevel1 ⟩
    have hpow : 2 ^ level.val ≤ 2 ^ level1.val :=
      Nat.pow_le_pow_right (by decide) (by omega)
    apply WP.spec_mono (virtual_root_loop.spec C root1 depth level1 hdepth (by omega)
      (by
        rw [hroot1, hlevel1, subtreeAt40_split, hroot, hza, Nat.zero_add,
          subtreeAt40_past _ _ _ hcov])
      (by scalar_tac))
    intro r hr; exact hr
  · simp only [WP.spec_ok]
    rename_i hge
    have : level.val = depth.val := by scalar_tac
    rw [← this]; exact hroot
termination_by depth.val - level.val
decreasing_by scalar_decr_tac

/-- **`virtual_root`**: from the root of the subtree covering the `len` nodes to that of the tree
of height `depth`. -/
@[step]
theorem merkle8526.virtual_root.spec (C : Array Bytes) (root : Node) (len depth : Std.Usize)
    (hC : C.size = len.val) (hdepth : depth.val ≤ 64) (hle : depthFor len.val ≤ depth.val)
    (hroot : bytes root.val = Eip8526.subtreeAt40 C (depthFor len.val) 0) :
    merkle8526.virtual_root root len depth ⦃ r =>
      bytes r.val = Eip8526.subtreeAt40 C depth.val 0 ⦄ := by
  unfold merkle8526.virtual_root
  step as ⟨ lev, hlev ⟩
  apply virtual_root_loop.spec C root depth lev hdepth
    (by rw [hlev, hC]; exact le_two_pow_depthFor _) (by rw [hlev]; exact hroot)
    (by rw [hlev]; exact hle)

/-! ## The bounded trees -/

/-- The leaves: node `k` is the subtree of height 0 at position `k`. -/
theorem leaves40 (l : List Node) (k : Nat) (hk : k < l.length) :
    (l[k]?.map fun n => bytes n.val) = some (Eip8526.subtreeAt40 (chunksOf l) 0 (k * 2 ^ 0)) := by
  rw [Nat.pow_zero, Nat.mul_one, subtreeAt40_leaf, chunksOf_getElem?]
  simp [List.getElem?_eq_getElem hk]

/-- The chunks of a slice of nodes all have 40 bytes: EthLib's width check passes. -/
theorem merkleizeBounded40_chunks (l : List Node) (limit : Option Nat) :
    Eip8526.merkleizeBounded40 (chunksOf l) limit =
      Eip8526.merkleizeBoundedUnchecked40 (chunksOf l) limit := by
  have hw : Eip8526.checkChunks40 (chunksOf l).toList = .ok () := by
    rw [Eip8526.checkChunks40_ok_iff]
    intro n hn
    simp only [chunksOf, List.toList_toArray, List.mem_map] at hn
    obtain ⟨ x, _, rfl ⟩ := hn
    simp
  unfold Eip8526.merkleizeBounded40
  rw [hw]
  rfl

/-- What the specification gives when the chunks fit: the root of the tree with the depth of
the limit (or of the chunks, without a limit). -/
theorem merkleizeBounded40_ok (chunks : Slice Node) (limit : Option Std.Usize)
    (hlimit : ∀ l, limit = some l → chunks.length ≤ l.val) :
    Eip8526.merkleizeBounded40 (chunksOf chunks.val) (limit.map (·.val)) =
      .ok (Eip8526.subtreeAt40 (chunksOf chunks.val)
        (depthFor ((limit.map (·.val)).getD chunks.length)) 0) := by
  rw [merkleizeBounded40_chunks]
  unfold Eip8526.merkleizeBoundedUnchecked40
  rcases limit with _ | l
  · simp [chunksOf_size]; rfl
  · have := hlimit l rfl
    have hn : ¬ l.val < (chunksOf chunks.val).size := by simp [chunksOf_size]; omega
    simp only [Option.map_some, Option.getD_some, hn, ↓reduceIte]
    rfl

/-- What the specification gives when the chunks exceed the limit: an error. -/
theorem merkleizeBounded40_over (chunks : Slice Node) (l : Std.Usize)
    (hover : l.val < chunks.length) :
    ∃ e, Eip8526.merkleizeBounded40 (chunksOf chunks.val) (some l.val) = .error e := by
  rw [merkleizeBounded40_chunks]
  unfold Eip8526.merkleizeBoundedUnchecked40
  have hn : l.val < (chunksOf chunks.val).size := by simp [chunksOf_size]; omega
  simp only [hn, ↓reduceIte]
  exact ⟨ _, rfl ⟩

/-- **`bounded_root`**: the root of the tree of `count ≥ |chunks|` leaves over `chunks`. -/
@[step]
theorem merkle8526.bounded_root.spec (chunks : Slice Node) (count : Std.Usize)
    (hc : chunks.length ≤ count.val) :
    merkle8526.bounded_root chunks count ⦃ r => ∃ root, r = .Ok root ∧
      bytes root.val = Eip8526.subtreeAt40 (chunksOf chunks.val) (depthFor count.val) 0 ⦄ := by
  have hC := chunksOf_size chunks.val
  have hd64 : depthFor count.val ≤ 64 := depthFor_le_64 _ (usize_lt count)
  have hle : depthFor chunks.length ≤ depthFor count.val := depthFor_le_depthFor hc
  have hn64 : depthFor chunks.length ≤ 64 := by omega
  unfold merkle8526.bounded_root
  step as ⟨ depth, hdepth ⟩
  step as ⟨ b, hb ⟩
  spec_split
  · rename_i hempty
    step as ⟨ a, ha ⟩
    have hza := bytes_zero_hashes40 depth.val (by omega) a ha
    have h0 : chunks.length = 0 := by scalar_tac
    refine ⟨ a, rfl, ?_ ⟩
    rw [hza, hdepth, subtreeAt40_past _ _ _ (by simp [hC, h0])]
  · rename_i hne
    have h1 : 1 ≤ chunks.length := by scalar_tac
    have hvirt : ∀ (root : Node) (len : Std.Usize), len.val = chunks.length →
        bytes root.val = Eip8526.subtreeAt40 (chunksOf chunks.val) (depthFor chunks.length) 0 →
        merkle8526.virtual_root root len depth ⦃ r => bytes r.val =
          Eip8526.subtreeAt40 (chunksOf chunks.val) (depthFor count.val) 0 ⦄ := by
      intro root len hlen hroot
      apply WP.spec_mono (merkle8526.virtual_root.spec (chunksOf chunks.val) root len depth
        (by simp [hC, hlen]) (by omega) (by rw [hlen, hdepth]; exact hle)
        (by rw [hlen]; exact hroot))
      intro r hr
      rw [hr, hdepth]
    split
    · rename_i hone
      have hone' : chunks.length = 1 := by scalar_tac
      step as ⟨ root, hroot ⟩
      step with hvirt root 1#usize (by rw [hone']; rfl)
        (by
          rw [hone', depthFor_one]
          have := leaves40 chunks.val 0 (by scalar_tac)
          rw [List.getElem?_eq_getElem (by scalar_tac), ← hroot] at this
          simpa using this) as ⟨ r, hr ⟩
      exact ⟨ r, rfl, hr ⟩
    · rename_i hone
      step as ⟨ r, v, hr, hv ⟩
      subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift,
        alloc.vec.Vec.deref_mut]
      have hvs : v.slice = chunks := Slice.ext _ _ (by simpa [alloc.vec.Vec.val] using hv)
      rw [hvs]
      have h0 : (0#usize).val = 0 := rfl
      step with merkle8526.real_root.spec (chunksOf chunks.val) chunks 0#usize h1
        (by simp only [h0, Nat.pow_zero, Nat.mul_one, hC]; scalar_tac)
        (by simp only [h0, Nat.pow_zero, Nat.mul_one, hC]; scalar_tac)
        (fun k hk => by simpa using leaves40 chunks.val k hk) (by simpa using hn64)
        as ⟨ root1, rest1, hroot1, hrest1 ⟩
      step with hvirt root1 chunks.len (by simp) (by simpa using hroot1) as ⟨ r, hr ⟩
      exact ⟨ r, rfl, hr ⟩

/-- **`merkleize_40` is EthLib's `merkleizeBounded40`**, with or without a limit: the same root,
or `ChunkCountExceedsLimit` where EthLib refuses the chunks. -/
@[step]
theorem merkle8526.merkleize_40.spec (chunks : Slice Node) (limit : Option Std.Usize) :
    merkle8526.merkleize_40 chunks limit ⦃ r =>
      Agrees40 r (Eip8526.merkleizeBounded40 (chunksOf chunks.val) (limit.map (·.val))) ∧
      ∀ e, r = .Err e → e = .ChunkCountExceedsLimit ⦄ := by
  unfold merkle8526.merkleize_40
  step as ⟨ c, hc ⟩
  rcases limit with _ | l
  · subst hc
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with merkle8526.bounded_root.spec chunks chunks.len (by simp) as ⟨ r, root, hr, hroot ⟩
    subst hr
    refine ⟨ ?_, fun e he => by cases he ⟩
    simp only [Agrees40]
    rw [merkleizeBounded40_ok chunks none (by simp)]
    simpa using hroot.symm
  · by_cases hover : l.val < chunks.len.val
    · simp only [hover, ↓reduceIte] at hc
      subst hc
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
      refine ⟨ ?_, fun e he => by cases he; rfl ⟩
      simp only [Agrees40, Option.map_some]
      exact merkleizeBounded40_over chunks l (by simpa using hover)
    · simp only [hover, ↓reduceIte] at hc
      subst hc
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hfit : chunks.length ≤ l.val := by simp at hover; omega
      step with merkle8526.bounded_root.spec chunks l hfit as ⟨ r, root, hr, hroot ⟩
      subst hr
      refine ⟨ ?_, fun e he => by cases he ⟩
      simp only [Agrees40]
      rw [merkleizeBounded40_ok chunks (some l) (by intro l' h; cases h; exact hfit)]
      simpa using hroot.symm

/-- **`merkleize_in_place_40` is EthLib's `merkleizeBounded40`**, same as `merkleize_40`. What is
left in `chunks` is unspecified; only its length is. -/
@[step]
theorem merkle8526.merkleize_in_place_40.spec (chunks : Slice Node) (limit : Option Std.Usize) :
    merkle8526.merkleize_in_place_40 chunks limit ⦃ r rest =>
      Agrees40 r (Eip8526.merkleizeBounded40 (chunksOf chunks.val) (limit.map (·.val))) ∧
      (∀ e, r = .Err e → e = .ChunkCountExceedsLimit) ∧
      rest.length = chunks.length ⦄ := by
  have hC := chunksOf_size chunks.val
  have hn64 : depthFor chunks.length ≤ 64 := depthFor_le_64 _ (by simpa using usize_lt chunks.len)
  unfold merkle8526.merkleize_in_place_40
  step as ⟨ c, hc ⟩
  rcases c with cap | e
  · -- The chunks fit: the capacity is the limit, or the number of chunks.
    have hfit : chunks.length ≤ cap.val ∧
        (limit.map (·.val)).getD chunks.length = cap.val := by
      rcases limit with _ | l
      · simp at hc; subst hc; simp
      · by_cases hover : l.val < chunks.val.length
        · simp [hover] at hc
        · simp [hover] at hc
          subst hc
          simp; omega
    obtain ⟨ hcap, hget ⟩ := hfit
    have hlimit : ∀ l, limit = some l → chunks.length ≤ l.val := by
      intro l hl; rw [hl] at hget; simp at hget; omega
    have hd64 : depthFor cap.val ≤ 64 := depthFor_le_64 _ (usize_lt cap)
    have hle : depthFor chunks.length ≤ depthFor cap.val := depthFor_le_depthFor hcap
    have hspec := merkleizeBounded40_ok chunks limit hlimit
    rw [hget] at hspec
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨ depth, hdepth ⟩
    step as ⟨ b, hb ⟩
    spec_split
    · rename_i hempty
      step as ⟨ a, ha ⟩
      have hza := bytes_zero_hashes40 depth.val (by omega) a ha
      have h0 : chunks.length = 0 := by scalar_tac
      refine ⟨ ?_, (fun e he => by cases he) ⟩
      simp only [Agrees40]
      rw [hspec, hza, hdepth, subtreeAt40_past _ _ _ (by simp [hC, h0])]
    · rename_i hne
      have h1 : 1 ≤ chunks.length := by scalar_tac
      have h0 : (0#usize).val = 0 := rfl
      step with merkle8526.real_root.spec (chunksOf chunks.val) chunks 0#usize h1
        (by simp only [h0, Nat.pow_zero, Nat.mul_one, hC]; scalar_tac)
        (by simp only [h0, Nat.pow_zero, Nat.mul_one, hC]; scalar_tac)
        (fun k hk => by simpa using leaves40 chunks.val k hk) (by simpa using hn64)
        as ⟨ root, rest, hroot, hrest ⟩
      step with merkle8526.virtual_root.spec (chunksOf chunks.val) root chunks.len depth
        (by simp [hC]) (by omega) (by simpa [hdepth] using hle) (by simpa using hroot)
        as ⟨ a, ha ⟩
      refine ⟨ ?_, (fun e he => by cases he), hrest ⟩
      simp only [Agrees40]
      rw [hspec, ha, hdepth]
  · -- The chunks exceed the limit.
    have hover : ∃ l, limit = some l ∧ l.val < chunks.val.length ∧
        e = .ChunkCountExceedsLimit := by
      rcases limit with _ | l
      · simp at hc
      · by_cases hover : l.val < chunks.val.length
        · simp [hover] at hc
          exact ⟨ l, rfl, hover, hc ⟩
        · simp [hover] at hc
    obtain ⟨ l, rfl, hl, rfl ⟩ := hover
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    refine ⟨ ?_, (fun e he => by cases he; rfl), rfl ⟩
    simp only [Agrees40, Option.map_some]
    exact merkleizeBounded40_over chunks l hl

/-! ## The progressive tree

`merkleize_progressive_40` hashes the windows of 1, 4, 16, … chunks one after the other, each into
the root of a perfect tree of height `2k` (`real_root`, then `virtual_root`), keeps the roots in
an array of 33, and folds them into the spine from the last one (`fold_spine`). EthLib's
`merkleizeProgressiveUnchecked40` is the `spine` of the roots of `progressiveWindows`. The loop
keeps: the roots computed so far, followed by the roots of the windows of the chunks not yet
read, are EthLib's roots. While chunks remain, every window so far was full, so the chunks read
are `1 + 4 + … + 4^(k-1)`: a `usize` count of chunks has at most 33 windows.
-/

/-- The root of a window of EthLib's progressive tree. -/
def winRoot : List Bytes × Nat → Bytes := fun (window, windowLevel) =>
  Eip8526.subtreeAt40 window.toArray (depthFor (4 ^ windowLevel)) 0

theorem merkleizeProgressiveUnchecked40_eq (L : List Bytes) :
    Eip8526.merkleizeProgressiveUnchecked40 L =
      spine Eip8526.combine40 Eip8526.zeroChunk40 ((progressiveWindows L 0).map winRoot) :=
  rfl

/-- A spine is a right fold. -/
theorem spine_eq_foldr {α : Type} (f : α → α → α) (z : α) (xs : List α) :
    spine f z xs = xs.foldr f z := by
  unfold spine
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [spineM, List.foldrM_cons, List.foldr_cons] at ih ⊢
    exact congrArg (f hd) ih

/-- The chunks of a slice of nodes all have 40 bytes: EthLib's width check passes. -/
theorem merkleizeProgressive40_chunks (l : List Node) :
    Eip8526.merkleizeProgressive40 (chunksOf l).toList =
      .ok (Eip8526.merkleizeProgressiveUnchecked40 (chunksOf l).toList) := by
  have hw : Eip8526.checkChunks40 (chunksOf l).toList = .ok () := by
    rw [Eip8526.checkChunks40_ok_iff]
    intro n hn
    simp only [chunksOf, List.toList_toArray, List.mem_map] at hn
    obtain ⟨ x, _, rfl ⟩ := hn
    simp
  unfold Eip8526.merkleizeProgressive40
  rw [hw]
  rfl

/-- The zero node is EthLib's zero chunk. -/
theorem bytes_zero_node : bytes merkle8526.ZERO_NODE_40.val = Eip8526.zeroChunk40 := by
  decide +kernel

/-- `1 + 4 + … + 4^(k-1)`: the chunks of the first `k` windows when they are full. -/
def geo (k : Nat) : Nat := (4 ^ k - 1) / 3

theorem geo_zero : geo 0 = 0 := rfl

theorem geo_succ (k : Nat) : geo (k + 1) = geo k + 4 ^ k := by
  unfold geo
  have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by decide)
  have : 4 ^ (k + 1) - 1 = (4 ^ k - 1) + 3 * 4 ^ k := by rw [Nat.pow_succ]; omega
  rw [this, Nat.add_mul_div_left _ _ (by decide)]

theorem geo_mono {k m : Nat} (h : k ≤ m) : geo k ≤ geo m := by
  unfold geo
  apply Nat.div_le_div_right
  have := Nat.pow_le_pow_right (by decide : 0 < 4) h
  omega

/-- No `usize` number of chunks reaches a 34th window. -/
theorem count_le_32 (count start len : Nat) (hg : start = geo count) (hlt : start < len)
    (hlen : len < 2 ^ 64) : count ≤ 32 := by
  by_contra hc
  have h33 : geo 33 ≤ geo count := geo_mono (by omega)
  have : 2 ^ 64 ≤ geo 33 := by unfold geo; norm_num
  omega

theorem depthFor_two_pow (d : Nat) : depthFor (2 ^ d) = d := by
  apply Nat.le_antisymm
  · exact depthFor_le_of_le_two_pow (Nat.le_refl _)
  · have := le_two_pow_depthFor (2 ^ d)
    exact (Nat.pow_le_pow_iff_right (by decide)).mp this

theorem four_pow (k : Nat) : 4 ^ k = 2 ^ (2 * k) := by
  rw [Nat.pow_mul]

theorem depthFor_four_pow (k : Nat) : depthFor (4 ^ k) = 2 * k := by
  rw [four_pow, depthFor_two_pow]

theorem usize_max_eq : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
  simp [Usize.max, UScalarTy.numBits, Usize.numBits]

/-- **`window k`**: the capacity `4^k` of window `k` and its height `2k`; the capacity
saturates at `usize::MAX` past the width of a `usize`. -/
@[step]
theorem merkle8526.window.spec (k : Std.Usize) (hk : k.val ≤ 32) :
    merkle8526.window k ⦃ size depth =>
      depth.val = 2 * k.val ∧
      (2 * k.val < UScalarTy.Usize.numBits → size.val = 4 ^ k.val) ∧
      (UScalarTy.Usize.numBits ≤ 2 * k.val → size.val = Usize.max) ⦄ := by
  unfold merkle8526.window
  step as ⟨ depth, hdepth ⟩
  have hbits : (UScalar.cast .Usize core.num.Usize.BITS).val = UScalarTy.Usize.numBits := by
    rw [UScalar.cast_val_eq]
    rcases System.Platform.numBits_eq with h64 | h64 <;>
      simp [core.num.Usize.BITS, UScalarTy.numBits, h64]
  simp only [lift, bind_ok]
  split
  · rename_i hge
    have hge' : UScalarTy.Usize.numBits ≤ depth.val := by
      have := hge; simp only [ge_iff_le, UScalar.le_equiv, hbits] at this; exact this
    simp only [WP.spec_ok]
    refine ⟨ hdepth, fun h => by omega, fun _ => by simp [core.num.Usize.MAX] ⟩
  · rename_i hlt
    have hlt' : depth.val < UScalarTy.Usize.numBits := by
      have := hlt; simp only [ge_iff_le, UScalar.le_equiv, hbits, not_le] at this; exact this
    step as ⟨ size, hsize, _ ⟩
    refine ⟨ hdepth, fun _ => ?_, fun h => by omega ⟩
    rw [hsize, Nat.shiftLeft_eq, Nat.one_mul, hdepth, ← four_pow]
    apply Nat.mod_eq_of_lt
    have : 4 ^ k.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [four_pow]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Usize.size_def, Usize.numBits_def]; exact this

/-- The loop of `fold_spine`: the roots `i - 1` down to 0, each combined with what follows. -/
theorem fold_spine_loop.spec (roots : Slice Node) (acc : Node) (i : Std.Usize)
    (hi : i.val ≤ roots.length) :
    merkle8526.fold_spine_loop roots acc i ⦃ r =>
      bytes r.val = ((roots.val.take i.val).map fun n => bytes n.val).foldr
        Eip8526.combine40 (bytes acc.val) ⦄ := by
  unfold merkle8526.fold_spine_loop
  spec_split
  · rename_i hpos
    step as ⟨ i1, hi1 ⟩
    have hii : i.val = i1.val + 1 := by scalar_tac
    have hib : i1.val < roots.val.length := by simp only [Slice.length] at hi; omega
    step as ⟨ a, ha ⟩
    step as ⟨ acc1, hacc1 ⟩
    apply WP.spec_mono (fold_spine_loop.spec roots acc1 i1 (by simp only [Slice.length]; omega))
    intro r hr
    rw [hr, hacc1]
    rw [hii, List.take_add_one, List.getElem?_eq_getElem hib, ← ha]
    simp [List.foldr_append]
  · rename_i h0
    have : i.val = 0 := by scalar_tac
    simp [this]
termination_by i.val
decreasing_by omega

/-- **`fold_spine`**: the spine over the first `count` roots, closed by the zero node. -/
@[step]
theorem merkle8526.fold_spine.spec (roots : Slice Node) (count : Std.Usize)
    (h : count.val ≤ roots.length) :
    merkle8526.fold_spine roots count ⦃ r =>
      bytes r.val = spine Eip8526.combine40 Eip8526.zeroChunk40
        ((roots.val.take count.val).map fun n => bytes n.val) ⦄ := by
  unfold merkle8526.fold_spine
  apply WP.spec_mono (fold_spine_loop.spec roots merkle8526.ZERO_NODE_40 count h)
  intro r hr
  rw [hr, bytes_zero_node, spine_eq_foldr]

/-- The loop of `merkleize_progressive_40`, from window `count`, whose first chunk is `start`. -/
theorem progressive_loop.spec (chunks : Slice Node) (roots : Array Node 33#usize)
    (count start : Std.Usize) (hstart : start.val ≤ chunks.length)
    (hgeo : start.val < chunks.length → start.val = geo count.val)
    (hcount : count.val ≤ 33) :
    merkle8526.merkleize_progressive_40_loop chunks roots count start ⦃ r =>
      ∃ root, r = .Ok root ∧ bytes root.val = spine Eip8526.combine40 Eip8526.zeroChunk40
        (((roots.val.take count.val).map fun n => bytes n.val) ++
          (progressiveWindows ((chunksOf chunks.val).toList.drop start.val) count.val).map
            winRoot) ⦄ := by
  unfold merkle8526.merkleize_progressive_40_loop
  dsimp only
  spec_split
  · rename_i hlt0
    have hlt : start.val < chunks.length := by scalar_tac
    have hg := hgeo hlt
    have hlen64 : chunks.length < 2 ^ 64 := by simpa using usize_lt chunks.len
    have hc32 : count.val ≤ 32 := count_le_32 _ _ _ hg hlt hlen64
    apply WP.spec_bind (merkle8526.window.spec count hc32)
    rintro ⟨ size, depth ⟩ ⟨ hdepth, hsmall, hbig ⟩
    have hdd : depthFor (4 ^ count.val) = depth.val := by rw [depthFor_four_pow, hdepth]
    have hd64 : depth.val ≤ 64 := by omega
    step as ⟨ rest, hrest ⟩
    have hrest' : rest.val = chunks.length - start.val := by scalar_tac
    have hrest2 : rest.val = chunks.val.length - start.val := hrest'
    have hlt2 : start.val < chunks.val.length := hlt
    have htake : (if rest < size then ok rest else ok size : Result Std.Usize) =
        ok (if rest < size then rest else size) := by split <;> rfl
    rw [htake, bind_ok]
    generalize htk : (if rest < size then rest else size) = take
    -- What the window takes: `min rest (4^count)` chunks, at least one.
    have hlenbits : chunks.length < 2 ^ UScalarTy.Usize.numBits := by
      have := chunks.len.hBounds; simpa using this
    have hmax : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := usize_max_eq
    have hbits1 : 1 ≤ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h64 | h64 <;> simp [UScalarTy.numBits, h64]
    have hpow4 : 2 ^ UScalarTy.Usize.numBits ≤ 4 ^ count.val ∨
        2 * count.val < UScalarTy.Usize.numBits := by
      by_cases hb : 2 * count.val < UScalarTy.Usize.numBits
      · exact Or.inr hb
      · left; rw [four_pow]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have htakev : take.val = min rest.val (4 ^ count.val) := by
      rw [← htk]
      split
      · rename_i hrs
        have hrs' : rest.val < size.val := hrs
        rcases hpow4 with h | h
        · omega
        · rw [hsmall h] at hrs'; omega
      · rename_i hrs
        have hrs' : size.val ≤ rest.val := by simpa using hrs
        rcases hpow4 with h | h
        · have hnb : UScalarTy.Usize.numBits ≤ 2 * count.val := by
            by_contra hc
            have : 4 ^ count.val < 2 ^ UScalarTy.Usize.numBits := by
              rw [four_pow]; exact Nat.pow_lt_pow_right (by decide) (by omega)
            omega
          rw [hbig hnb, hmax] at hrs'
          rw [hbig hnb, hmax]; omega
        · rw [hsmall h] at hrs' ⊢; omega
    have htake1 : 1 ≤ take.val := by
      rw [htakev]; have := Nat.one_le_pow count.val 4 (by decide); omega
    have htakele : take.val ≤ rest.val := by rw [htakev]; omega
    step as ⟨ i2, hi2 ⟩
    step as ⟨ s, hs, hslen ⟩
    step as ⟨ r, v, hr, hv ⟩
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift,
      alloc.vec.Vec.deref_mut]
    have hvs : v.slice = s := Slice.ext _ _ (by simpa [alloc.vec.Vec.val] using hv)
    rw [hvs]
    have hsl : s.length = take.val := by simp only [hslen, hi2]; omega
    have hC := chunksOf_size s.val
    have hn64 : depthFor s.length ≤ 64 := depthFor_le_64 _ (by omega)
    have h0 : (0#usize).val = 0 := rfl
    step with merkle8526.real_root.spec (chunksOf s.val) s 0#usize (by scalar_tac)
      (by simp only [h0, Nat.pow_zero, Nat.mul_one, hC]; scalar_tac)
      (by simp only [h0, Nat.pow_zero, Nat.mul_one, hC]; scalar_tac)
      (fun k hk => by simpa using leaves40 s.val k hk) (by simpa using hn64)
      as ⟨ root, rest1, hroot, hrest1 ⟩
    have hdle : depthFor take.val ≤ depth.val := by
      rw [← hdd]
      exact depthFor_le_depthFor (by rw [htakev]; omega)
    step with merkle8526.virtual_root.spec (chunksOf s.val) root take depth
      (by rw [hC]; exact hsl) hd64 hdle
      (by rw [hroot, Nat.zero_add, hsl])
      as ⟨ a, ha ⟩
    step as ⟨ a1, ha1 ⟩
    step as ⟨ count1, hcount1 ⟩
    have hcnt : count1.val = count.val + 1 := by simpa using hcount1
    -- Where the next window starts.
    have hnext : i2.val = chunks.length ∨ i2.val = geo count1.val := by
      rw [hi2, hcnt, geo_succ, ← hg]
      rcases Nat.lt_or_ge rest.val (4 ^ count.val) with h | h
      · left; rw [htakev]; omega
      · right; rw [htakev]; omega
    apply WP.spec_mono (progressive_loop.spec chunks a1 count1 i2 (by omega)
      (by
        intro hlt2
        rcases hnext with h | h
        · omega
        · exact h)
      (by omega))
    intro r ⟨ root', hr', hroot' ⟩
    refine ⟨ root', hr', ?_ ⟩
    -- The new root joins the prefix; the window it covers leaves the rest.
    have hDl : (chunks.val.drop start.val).length = rest.val := by
      rw [List.length_drop]; omega
    have hDT : (chunks.val.drop start.val).take (4 ^ count.val) =
        (chunks.val.drop start.val).take take.val := by
      rcases Nat.lt_or_ge rest.val (4 ^ count.val) with h | h
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      · rw [htakev, Nat.min_eq_right h]
    have hLe : (chunksOf chunks.val).toList = chunks.val.map fun n => bytes n.val := by
      simp [chunksOf]
    have hD : (chunksOf chunks.val).toList.drop start.val ≠ [] := by
      rw [hLe, ← List.map_drop]
      intro h
      have h2 : chunks.val.drop start.val = [] := List.map_eq_nil_iff.mp h
      rw [List.drop_eq_nil_iff] at h2
      omega
    have hdrop : ((chunksOf chunks.val).toList.drop start.val).drop (4 ^ count.val) =
        (chunksOf chunks.val).toList.drop i2.val := by
      rcases Nat.lt_or_ge rest.val (4 ^ count.val) with h | h
      · rw [List.drop_eq_nil_of_le (by rw [hLe, List.length_drop, List.length_map]; omega),
          List.drop_eq_nil_of_le (by rw [hLe, List.length_map, hi2, htakev]; omega)]
      · rw [List.drop_drop]; congr 1; rw [hi2, htakev, Nat.min_eq_right h]
    have hwin : progressiveWindows ((chunksOf chunks.val).toList.drop start.val) count.val =
        (((chunksOf chunks.val).toList.drop start.val).take (4 ^ count.val), count.val) ::
          progressiveWindows ((chunksOf chunks.val).toList.drop i2.val) (count.val + 1) := by
      rw [progressiveWindows]
      simp only [List.isEmpty_iff, hD, ↓reduceIte, hdrop]
    have hpre : (a1.val.take count1.val).map (fun n => bytes n.val) =
        (roots.val.take count.val).map (fun n => bytes n.val) ++ [bytes a.val] := by
      rw [ha1, hcnt]
      simp only [Aeneas.Std.Array.set_val_eq]
      rw [List.take_add_one, List.take_set, List.set_eq_of_length_le (by simp),
        List.getElem?_set_self (by simp; omega)]
      simp
    have hX : (((chunksOf chunks.val).toList.drop start.val).take (4 ^ count.val)).toArray =
        chunksOf s.val := by
      rw [hLe, hs]
      simp only [chunksOf, List.slice, hi2, Nat.add_sub_cancel_left]
      rw [← List.map_drop, ← List.map_take, hDT]
    have hwroot : winRoot (((chunksOf chunks.val).toList.drop start.val).take (4 ^ count.val),
        count.val) = bytes a.val := by
      rw [ha]
      simp only [winRoot]
      rw [hX, hdd]
    rw [hroot', hpre, hcnt, hwin, List.map_cons, hwroot, List.append_assoc,
      List.singleton_append]
  · rename_i hge
    have heq : start.val = chunks.length := by scalar_tac
    simp only [lift, bind_ok]
    step with merkle8526.fold_spine.spec (Array.to_slice roots) count
      (by simp [Array.to_slice]; omega) as ⟨ a, ha ⟩
    refine ⟨ a, rfl, ?_ ⟩
    rw [ha, heq]
    have hnil : (chunksOf chunks.val).toList.drop chunks.length = [] :=
      List.drop_eq_nil_of_le (by simp [chunksOf])
    rw [hnil, progressiveWindows]
    simp [Array.to_slice]
termination_by chunks.length - start.val
decreasing_by simp_wf; omega

/-- **`merkleize_progressive_40` is EthLib's `merkleizeProgressive40`** (EIP-7916): the same
root, and it never fails. -/
@[step]
theorem merkle8526.merkleize_progressive_40.spec (chunks : Slice Node) :
    merkle8526.merkleize_progressive_40 chunks ⦃ r =>
      Agrees40 r (Eip8526.merkleizeProgressive40 (chunksOf chunks.val).toList) ∧
      ∃ root, r = .Ok root ⦄ := by
  unfold merkle8526.merkleize_progressive_40
  dsimp only
  step with progressive_loop.spec chunks (Array.repeat 33#usize merkle8526.ZERO_NODE_40)
    0#usize 0#usize (by simp) (fun _ => rfl) (by simp) as ⟨ r, root, hr, hroot ⟩
  subst hr
  refine ⟨ ?_, root, rfl ⟩
  simp only [Agrees40]
  rw [merkleizeProgressive40_chunks, merkleizeProgressiveUnchecked40_eq, hroot]
  simp

end Libssz.Eip8526
