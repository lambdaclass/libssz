module
public import Libssz.Merkle.Code.Funs
public import Libssz.Merkle.Proofs.Keccak40
public import Libssz.Merkle.Proofs.Zero40
public import Libssz.Proofs.Bytes
public import EthLib.Serialization.Ssz.Merkle.Scheme40
@[expose] public section

/-!
# Lawful 40-byte SSZ Hashers

Defines `Lawful40 hash inst h` tying a `MerkleHasher40` implementation to both a 40-byte
hash function `hash` and its `zeroRoot40 hash` table, and instantiates it for both
`Shake256Hasher40` (`shake256_320Bytes`) and `Keccak40Hasher` (`keccak320Bytes`) with zero
cryptographic axioms.
-/

open Aeneas Aeneas.Std Result
open libssz_merkle
open Libssz.Proofs (byte bytes)
open EthLib.Cryptography.Hash.Keccak
open EthLib.Serialization.Ssz

namespace Libssz.Merkle

abbrev Node40 := Array Std.U8 40#usize

/-- Specification of a 40-byte Merkle hasher against an EthLib 40-byte hash function. -/
structure Lawful40 (hash : ByteArray → ByteArray) {H : Type}
    (inst : merkle40.MerkleHasher40 H) (h : H) : Prop where
  hash_pair_40 : ∀ (a b : Node40),
    inst.hash_pair_40 h a b ⦃ r =>
      bytes r.val = combine40 hash (bytes a.val) (bytes b.val) ⦄
  zero_hash_40 : ∀ (d : Std.Usize), d.val ≤ 64 →
    inst.zero_hash_40 h d ⦃ r =>
      bytes r.val = zeroRoot40 hash d.val ⦄

/-- `Shake256Hasher40` satisfies `Lawful40 shake256_320Bytes`. -/
theorem Shake256Hasher40.lawful :
    Lawful40 shake256_320Bytes
      merkle40.Shake256Hasher40.Insts.Libssz_merkleMerkle40MerkleHasher40 () where
  hash_pair_40 a b := by
    change keccak40.shake256_pair_40 a b ⦃ r =>
      bytes r.val = combine40 shake256_320Bytes (bytes a.val) (bytes b.val) ⦄
    apply WP.spec_mono (Keccak40.shake256_pair_40.spec a b)
    intro r hr
    rw [hr]
    unfold combine40
    have happ : ByteArray.mk (bytes a.val ++ bytes b.val) =
        ByteArray.mk (bytes a.val) ++ ByteArray.mk (bytes b.val) := by
      apply ByteArray.ext; simp [ByteArray.data_append]
    rw [happ]
  zero_hash_40 d hd := by
    change Array.index_usize merkle40.ZERO_HASHES_SHAKE256_40 d ⦃ r =>
      bytes r.val = zeroRoot40 shake256_320Bytes d.val ⦄
    have hlt : d.val < merkle40.ZERO_HASHES_SHAKE256_40.val.length := by
      have hp := merkle40.ZERO_HASHES_SHAKE256_40.property
      scalar_tac
    step as ⟨ r, hr ⟩
    have hre : r = merkle40.ZERO_HASHES_SHAKE256_40.val[d.val]! := by
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hr
    rw [hre]
    exact shake256ZeroRow_eq d.val hd

/-- `Keccak40Hasher` satisfies `Lawful40 keccak320Bytes`. -/
theorem Keccak40Hasher.lawful :
    Lawful40 keccak320Bytes
      merkle40.Keccak40Hasher.Insts.Libssz_merkleMerkle40MerkleHasher40 () where
  hash_pair_40 a b := by
    change keccak40.keccak_pair_40 a b ⦃ r =>
      bytes r.val = combine40 keccak320Bytes (bytes a.val) (bytes b.val) ⦄
    apply WP.spec_mono (Keccak40.keccak_pair_40.spec a b)
    intro r hr
    rw [hr]
    unfold combine40
    have happ : ByteArray.mk (bytes a.val ++ bytes b.val) =
        ByteArray.mk (bytes a.val) ++ ByteArray.mk (bytes b.val) := by
      apply ByteArray.ext; simp [ByteArray.data_append]
    rw [happ]
  zero_hash_40 d hd := by
    change Array.index_usize merkle40.ZERO_HASHES_KECCAK_40 d ⦃ r =>
      bytes r.val = zeroRoot40 keccak320Bytes d.val ⦄
    have hlt : d.val < merkle40.ZERO_HASHES_KECCAK_40.val.length := by
      have hp := merkle40.ZERO_HASHES_KECCAK_40.property
      scalar_tac
    step as ⟨ r, hr ⟩
    have hre : r = merkle40.ZERO_HASHES_KECCAK_40.val[d.val]! := by
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hr
    rw [hre]
    exact keccakZeroRow_eq d.val hd

/-- One parent of a layer of 40-byte nodes, with `zero` standing in for a missing right sibling. -/
def parentOf40 (hash : ByteArray → ByteArray) (src : List Node40) (zero : Node40) (j : Nat) :
    Bytes :=
  let left := (src[2 * j]?).map (fun n => bytes n.val) |>.getD (bytes zero.val)
  let right := (src[2 * j + 1]?).map (fun n => bytes n.val) |>.getD (bytes zero.val)
  combine40 hash left right

/-- Postcondition of `layer_in_place_40`. -/
def LayerPost40 (hash : ByteArray → ByteArray) (src : List Node40) (zero : Node40)
    (out : Slice Node40) : Prop :=
  out.length = src.length ∧
  (∀ j, j < (src.length + 1) / 2 →
    (out.val[j]?.map fun n => bytes n.val) = some (parentOf40 hash src zero j))

private theorem getElem?_of_eq40 (l : List Node40) (i j : Nat) (hi : i < l.length)
    (a : Node40) (ha : a = l[i]) (hij : i = j) : l[j]? = some a := by
  subst hij; rw [List.getElem?_eq_getElem hi, ← ha]

private theorem parentOf40_eq (hash : ByteArray → ByteArray) (src : List Node40) (zero : Node40)
    (j : Nat) (a b : Node40)
    (ha : src[2 * j]? = some a)
    (hb : (src[2 * j + 1]?).getD zero = b) :
    parentOf40 hash src zero j = combine40 hash (bytes a.val) (bytes b.val) := by
  unfold parentOf40
  rw [ha]
  cases h : src[2 * j + 1]? with
  | none =>
    rw [h] at hb; simp only [Option.getD_none] at hb; subst hb; rfl
  | some c =>
    rw [h] at hb; simp only [Option.getD_some] at hb; subst hb; rfl

theorem layer_in_place_40_loop.spec {H : Type} {inst : merkle40.MerkleHasher40 H} {h : H}
    {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h)
    (nodes : Slice Node40) (zero : Node40) (pairs k : Std.Usize)
    (src : List Node40) (hlen : nodes.length = src.length)
    (hsrc : ∀ j, k.val ≤ j → nodes.val[j]? = src[j]?)
    (hpairs : pairs.val = src.length / 2) (hk : k.val ≤ pairs.val) :
    merkle40.layer_in_place_40_loop inst h nodes pairs k ⦃ r =>
      r.length = nodes.length ∧
      (∀ j, k.val ≤ j → j < pairs.val →
        (r.val[j]?.map fun n => bytes n.val) = some (parentOf40 hash src zero j)) ∧
      (∀ j, j < k.val ∨ pairs.val ≤ j → r.val[j]? = nodes.val[j]?) ⦄ := by
  unfold merkle40.layer_in_place_40_loop
  spec_split
  · step as ⟨ i, hi ⟩
    step as ⟨ a, ha ⟩
    step as ⟨ i1, hi1 ⟩
    step as ⟨ a1, ha1 ⟩
    have hp := hl.hash_pair_40
    step with hp as ⟨ parent, hparent ⟩
    step as ⟨ s, hs ⟩
    step as ⟨ k1, hk1 ⟩
    have hsl : s.length = nodes.length := by
      rw [hs]; simp only [Slice.length, Slice.set_val_eq, List.length_set]
    apply WP.spec_mono (layer_in_place_40_loop.spec hl s zero pairs k1 src (by rw [hsl, hlen])
      (by
        intro j hj
        rw [hs, Slice.set_val_eq, List.getElem?_set_ne (by scalar_tac)]
        exact hsrc j (by scalar_tac))
      hpairs (by scalar_tac))
    intro r ⟨ hrl, hpar, hrest ⟩
    refine ⟨ by rw [hrl, hsl], ?_, ?_ ⟩
    · intro j hj1 hj2
      by_cases hjk : j = k.val
      · subst hjk
        rw [hrest k.val (Or.inl (by scalar_tac)), hs, Slice.set_val_eq,
          List.getElem?_set_self (by scalar_tac)]
        simp only [Option.map_some, hparent]
        rw [parentOf40_eq hash src zero k.val a a1]
        · rw [← hsrc (2 * k.val) (by omega)]
          exact getElem?_of_eq40 _ i.val _ (by scalar_tac) a ha (by scalar_tac)
        · rw [← hsrc (2 * k.val + 1) (by omega),
            getElem?_of_eq40 _ i1.val _ (by scalar_tac) a1 ha1 (by scalar_tac)]
          rfl
      · exact hpar j (by scalar_tac) hj2
    · intro j hj
      rw [hrest j (by scalar_tac), hs, Slice.set_val_eq, List.getElem?_set_ne (by scalar_tac)]
  · simp only [WP.spec_ok]
    exact ⟨ by trivial, fun j h1 h2 => by scalar_tac, fun j _ => by trivial ⟩
termination_by pairs.val - k.val
decreasing_by scalar_decr_tac

theorem layer_in_place_40.spec {H : Type} {inst : merkle40.MerkleHasher40 H} {h : H}
    {hash : ByteArray → ByteArray} (hl : Lawful40 hash inst h)
    (nodes : Slice Node40) (zero : Node40) :
    merkle40.layer_in_place_40 inst h nodes zero ⦃ r => LayerPost40 hash nodes.val zero r ⦄ := by
  unfold merkle40.layer_in_place_40
  step as ⟨ pairs, hpairs ⟩
  step with layer_in_place_40_loop.spec hl nodes zero pairs 0#usize nodes.val rfl
    (fun j _ => rfl) (by scalar_tac) (by scalar_tac) as ⟨ n1, hl1, hpar1, hrest1 ⟩
  step as ⟨ i2, hi2 ⟩
  spec_split
  · rename_i hone
    have hone' : i2.val = 1 := by rw [hone]; rfl
    step as ⟨ i3, hi3 ⟩
    step as ⟨ a, ha ⟩
    have hp := hl.hash_pair_40
    step with hp as ⟨ parent, hparent ⟩
    step as ⟨ r, hr ⟩
    refine ⟨ ?_, ?_ ⟩
    · rw [hr]; simp only [Slice.length, Slice.set_val_eq, List.length_set]; exact hl1
    · intro j hj
      by_cases hjk : j = pairs.val
      · subst hjk
        rw [hr, Slice.set_val_eq, List.getElem?_set_self (by scalar_tac)]
        simp only [Option.map_some, hparent]
        rw [parentOf40_eq hash nodes.val zero pairs.val a zero]
        · rw [← hrest1 (2 * pairs.val) (Or.inr (by scalar_tac))]
          exact getElem?_of_eq40 _ i3.val _ (by scalar_tac) a ha (by scalar_tac)
        · rw [List.getElem?_eq_none (by scalar_tac)]
          rfl
      · rw [hr, Slice.set_val_eq, List.getElem?_set_ne (Ne.symm hjk)]
        exact hpar1 j (Nat.zero_le _) (by scalar_tac)
  · simp only [WP.spec_ok]
    refine ⟨ hl1, ?_ ⟩
    intro j hj
    exact hpar1 j (Nat.zero_le _) (by scalar_tac)

end Libssz.Merkle
