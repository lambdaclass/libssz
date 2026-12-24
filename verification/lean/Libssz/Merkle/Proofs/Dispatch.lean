module
public import Libssz.Merkle.Proofs.Avx2
public import Libssz.Merkle.Proofs.Avx512
public import Libssz.Merkle.Proofs.Hasher
@[expose] public section

/-!
# The choice of the kernel

`x86::hash_layer` hashes a layer in groups with a wide kernel, when the CPU has one that pays
off, and the pairs that are left with the SHA-NI kernel or one by one. `hash_layer.spec` says that
the layer is the one of the specification **for every combination of CPU features**: the three
fields of `Cpu` are arbitrary booleans. So a wrong choice can only cost time. That a field is
only true if the CPU has the instructions is what `Cpu::detect` is trusted with.
-/

open Aeneas Aeneas.Std Result
open libssz_merkle
open Libssz.Proofs (byte bytes)

namespace Libssz.Merkle

/-- `hash_pair` of the hasher that is used without any kernel: the specification's `combine`. -/
def LawfulPair {H : Type} (inst : Sha256Hasher H) (plain : H) : Prop :=
  ∀ a b, inst.hash_pair plain a b ⦃ r =>
    bytes r.val = EthLib.Serialization.Ssz.combine (bytes a.val) (bytes b.val) ⦄

/-- The parents from `k` on, one by one. -/
theorem one_by_one_loop.spec {H : Type} (inst : Sha256Hasher H) (plain : H)
    (hp : LawfulPair inst plain) (below level : Slice Node) (in_place : Bool) (zero : Node)
    (total k : Std.Usize) (src : List Node)
    (hlen : (sourceOf in_place below level).length = src.length)
    (hsrc : ∀ j, k.val ≤ j → (sourceOf in_place below level).val[j]? = src[j]?)
    (htotal : 2 * total.val ≤ src.length + 1)
    (hk : k.val ≤ total.val) (hlevel : total.val ≤ level.length) :
    x86.one_by_one_loop inst plain below level in_place zero total k ⦃ level' =>
      level'.length = level.length ∧
      (∀ j, k.val ≤ j → j < total.val →
        (level'.val[j]?.map fun n => bytes n.val) = some (parentOf src zero j)) ∧
      (∀ j, j < k.val ∨ total.val ≤ j → level'.val[j]? = level.val[j]?) ⦄ := by
  unfold x86.one_by_one_loop
  spec_split
  · simp only [source_eq, bind_ok]
    have hsl : (sourceOf in_place below level).val.length = src.length := hlen
    have hkt : k.val < total.val := by scalar_tac
    step as ⟨ i, hi ⟩
    step as ⟨ a, ha ⟩
    step as ⟨ a1, ha1 ⟩
    step with hp a a1 as ⟨ parent, hparent ⟩
    step as ⟨ s, hs ⟩
    step as ⟨ k1, hk1 ⟩
    have hsl' : s.length = level.length := by rw [hs]; simp
    have hsv : s.val = level.val.set k.val parent := by rw [hs]; simp
    have hget : ∀ j, j ≠ k.val → s.val[j]? = level.val[j]? := by
      intro j hj
      rw [hsv, List.getElem?_set_ne (Ne.symm hj)]
    apply WP.spec_mono (one_by_one_loop.spec inst plain hp below s in_place zero total k1 src
      (by rw [sourceOf_length in_place below level s hsl']; exact hlen)
      (by
        intro j hj
        rw [sourceOf_getElem? in_place below level s j (hget j (by omega))]
        exact hsrc j (by omega))
      htotal (by omega) (by omega))
    intro level' ⟨ hl, hpar, hrest ⟩
    refine ⟨ hl.trans hsl', ?_, ?_ ⟩
    · intro j h1 h2
      by_cases hj : j = k.val
      · have hkl : k.val < level.val.length := by scalar_tac
        rw [hrest j (Or.inl (by omega)), hj, hsv, List.getElem?_set_self hkl, Option.map_some,
          hparent]
        rw [parentOf_eq src zero k.val a a1
          (src_node below level in_place src k hsrc i _ (by scalar_tac) a ha hi (by omega))
          (by rw [← hsrc _ (by omega), ha1])]
      · exact hpar j (by omega) h2
    · intro j hj
      rw [hrest j (by omega), hget j (by omega)]
  · simp only [WP.spec_ok]
    exact ⟨ by trivial, fun j h1 h2 => by scalar_tac, fun j _ => by trivial ⟩
termination_by total.val - k.val
decreasing_by scalar_decr_tac

/-- What the wide kernel leaves for the rest: the first `k` parents are done, and the nodes that
the others need are intact. -/
def Started (below level level1 : Slice Node) (in_place : Bool) (zero : Node) (k : Std.Usize) :
    Prop :=
  level1.length = level.length ∧
  k.val ≤ (sourceOf in_place below level).length / 2 + (sourceOf in_place below level).length % 2 ∧
  (∀ j, j < k.val → (level1.val[j]?.map fun n => bytes n.val) =
    some (parentOf (sourceOf in_place below level).val zero j)) ∧
  (∀ j, k.val ≤ j → level1.val[j]? = level.val[j]?)

theorem Started.zero (below level : Slice Node) (in_place : Bool) (zero : Node) :
    Started below level level in_place zero 0#usize :=
  ⟨ rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => rfl ⟩

@[step]
theorem choose_groups.spec (cpu : x86.Cpu) : x86.choose_groups cpu ⦃ _ min => 0 < min.val ⦄ := by
  unfold x86.choose_groups
  have h1 : 0 < x86.AVX512_MIN_WITH_SHA.val := by simp [x86.AVX512_MIN_WITH_SHA]
  have h2 : 0 < x86.MIN_WITHOUT_SHA.val := by simp [x86.MIN_WITHOUT_SHA]
  split_ifs <;> simp only [WP.spec_ok, WP.uncurry'_pair] <;> assumption

/-- A layer of any length, whatever the CPU has. -/
theorem x86_hash_any_layer.spec {H : Type} (inst : Sha256Hasher H) (plain : H)
    (hp : LawfulPair inst plain) (cpu : x86.Cpu) (below level : Slice Node) (in_place : Bool)
    (zero : Node)
    (h : (sourceOf in_place below level).length / 2 +
      (sourceOf in_place below level).length % 2 ≤ level.length) :
    x86.hash_any_layer inst plain cpu below level in_place zero ⦃ r =>
      r.length = level.length ∧
      (∀ j, j < (sourceOf in_place below level).length / 2 +
            (sourceOf in_place below level).length % 2 →
          (r.val[j]?.map fun n => bytes n.val) =
            some (parentOf (sourceOf in_place below level).val zero j)) ∧
      (∀ j, (sourceOf in_place below level).length / 2 +
            (sourceOf in_place below level).length % 2 ≤ j →
          r.val[j]? = level.val[j]?) ⦄ := by
  unfold x86.hash_any_layer
  simp only [source_eq, bind_ok]
  step as ⟨ groups, min, hmin ⟩
  step as ⟨ i, hi ⟩
  step as ⟨ i1, hi1 ⟩
  step as ⟨ i2, hi2 ⟩
  have hlenv : (Slice.len (sourceOf in_place below level)).val =
      (sourceOf in_place below level).length := by simp
  apply WP.spec_bind (Pₘ := fun p => Started below level p.1 in_place zero p.2)
  · split
    · exact (WP.spec_ok _).mpr (Started.zero below level in_place zero)
    · cases groups with
      | None => exact (WP.spec_ok _).mpr (Started.zero below level in_place zero)
      | Avx2 =>
        step with Avx2.hash_layer.spec below level in_place zero min hmin h as
          ⟨ k1, level2, h1, h2, h3, h4 ⟩
        exact ⟨ h1, h2, h3, h4 ⟩
      | Avx512 =>
        step with Avx512.hash_layer.spec below level in_place zero min hmin h as
          ⟨ k1, level2, h1, h2, h3, h4 ⟩
        exact ⟨ h1, h2, h3, h4 ⟩
  intro ⟨ level1, k ⟩ ⟨ hl, hk, hdone, hintact ⟩
  dsimp only at hl hk hdone hintact ⊢
  have hslen : (sourceOf in_place below level1).length =
      (sourceOf in_place below level).val.length := sourceOf_length in_place below level level1 hl
  have hsame : ∀ j, k.val ≤ j → (sourceOf in_place below level1).val[j]? =
      (sourceOf in_place below level).val[j]? :=
    fun j hj => sourceOf_getElem? in_place below level level1 j (hintact j hj)
  -- The rest of the layer, however it is hashed, completes what the groups left.
  have finish : ∀ r : Slice Node, r.length = level1.length ∧
      (∀ j, k.val ≤ j → j < (sourceOf in_place below level).val.length / 2 +
          (sourceOf in_place below level).val.length % 2 →
        (r.val[j]?.map fun n => bytes n.val) =
          some (parentOf (sourceOf in_place below level).val zero j)) ∧
      (∀ j, j < k.val ∨ (sourceOf in_place below level).val.length / 2 +
          (sourceOf in_place below level).val.length % 2 ≤ j →
        r.val[j]? = level1.val[j]?) →
      r.length = level.length ∧
      (∀ j, j < (sourceOf in_place below level).length / 2 +
            (sourceOf in_place below level).length % 2 →
          (r.val[j]?.map fun n => bytes n.val) =
            some (parentOf (sourceOf in_place below level).val zero j)) ∧
      (∀ j, (sourceOf in_place below level).length / 2 +
            (sourceOf in_place below level).length % 2 ≤ j →
          r.val[j]? = level.val[j]?) := by
    intro r ⟨ hrl, hpar, hrest ⟩
    refine ⟨ hrl.trans hl, ?_, ?_ ⟩
    · intro j hj
      by_cases hjk : j < k.val
      · rw [hrest j (Or.inl hjk)]
        exact hdone j hjk
      · exact hpar j (by omega) hj
    · intro j hj
      rw [hrest j (Or.inr hj)]
      exact hintact j (hk.trans hj)
  split
  · exact WP.spec_mono (hash_layer_from.spec below level1 in_place zero k
      (sourceOf in_place below level).val hslen hsame hk (by rw [hl]; exact h)) finish
  · unfold x86.one_by_one
    simp only [source_eq, bind_ok]
    step as ⟨ t, ht ⟩
    step as ⟨ t1, ht1 ⟩
    step as ⟨ total, htot ⟩
    have hlen1 : (Slice.len (sourceOf in_place below level1)).val =
        (sourceOf in_place below level).val.length := by rw [← hslen]; simp
    have htotal : total.val = (sourceOf in_place below level).val.length / 2 +
        (sourceOf in_place below level).val.length % 2 := by omega
    have hk' : k.val ≤ (sourceOf in_place below level).val.length / 2 +
        (sourceOf in_place below level).val.length % 2 := hk
    have h' : (sourceOf in_place below level).val.length / 2 +
        (sourceOf in_place below level).val.length % 2 ≤ level.length := h
    have hloop := one_by_one_loop.spec inst plain hp below level1 in_place zero total k
      (sourceOf in_place below level).val hslen hsame (by omega) (by omega) (by omega)
    rw [htotal] at hloop
    exact WP.spec_mono hloop finish

/-- **A layer, whatever the CPU has.** `level` gets the parents according to the specification
for every value of `cpu`, and does not fail. -/
theorem x86_hash_layer.spec {H : Type} (inst : Sha256Hasher H) (plain : H)
    (hp : LawfulPair inst plain) (cpu : x86.Cpu) (below level : Slice Node) (in_place : Bool)
    (zero : Node)
    (h : (sourceOf in_place below level).length / 2 +
      (sourceOf in_place below level).length % 2 ≤ level.length) :
    x86.hash_layer inst plain cpu below level in_place zero ⦃ r =>
      r.length = level.length ∧
      (∀ j, j < (sourceOf in_place below level).length / 2 +
            (sourceOf in_place below level).length % 2 →
          (r.val[j]?.map fun n => bytes n.val) =
            some (parentOf (sourceOf in_place below level).val zero j)) ∧
      (∀ j, (sourceOf in_place below level).length / 2 +
            (sourceOf in_place below level).length % 2 ≤ j →
          r.val[j]? = level.val[j]?) ⦄ := by
  unfold x86.hash_layer
  simp only [source_eq, bind_ok]
  split
  · rename_i htwo
    have hlen : (sourceOf in_place below level).length = 2 := by
      have := congrArg (·.val) htwo
      simpa using this
    split
    · apply WP.spec_mono (hash_one.spec below level in_place zero hlen (by omega))
      intro r ⟨ hl, hfirst, hrest ⟩
      refine ⟨ hl, ?_, fun j hj => hrest j (by omega) ⟩
      intro j hj
      have hj0 : j = 0 := by omega
      rw [hj0]
      exact hfirst
    · exact x86_hash_any_layer.spec inst plain hp cpu below level in_place zero h
  · exact x86_hash_any_layer.spec inst plain hp cpu below level in_place zero h

/-! ## The hasher -/

/-- The methods of `Sha2Hasher` (`lib.rs`) on a CPU with the features `cpu`. `hash` and `plain`,
the `hash_pair` that the `sha2` crate computes, are parameters. -/
def cpuHasher {H : Type} (hash : Unit → Slice Std.U8 → Result Node) (inst : Sha256Hasher H)
    (plain : H) (cpu : x86.Cpu) : Sha256Hasher Unit where
  hash := hash
  hash_pair := fun _ a b => if cpu.sha then shani.hash_pair a b else inst.hash_pair plain a b
  hash_layer := fun _ nodes out zero => x86.hash_layer inst plain cpu nodes out false zero
  hash_layer_in_place := fun _ nodes zero =>
    x86.hash_layer inst plain cpu emptyNodes nodes true zero

/-- **The hasher satisfies the specification on every CPU**: with any combination of SHA-NI, AVX2
and AVX-512, if the `hash_pair` of the `sha2` crate computes `combine`. -/
theorem cpu_lawful {H : Type} (hash : Unit → Slice Std.U8 → Result Node) (inst : Sha256Hasher H)
    (plain : H) (hp : LawfulPair inst plain) (cpu : x86.Cpu) :
    Lawful (cpuHasher hash inst plain cpu) () where
  hash_pair a b := by
    simp only [cpuHasher]
    split
    · exact hash_pair.spec a b
    · exact hp a b
  hash_layer nodes out zero h :=
    x86_hash_layer.spec inst plain hp cpu nodes out false zero h
  hash_layer_in_place nodes zero :=
    x86_hash_layer.spec inst plain hp cpu emptyNodes nodes true zero
      (by simp only [sourceOf, ite_true]; omega)

end Libssz.Merkle
