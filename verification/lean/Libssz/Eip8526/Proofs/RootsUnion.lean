module
public import Libssz.Eip8526.Proofs.Roots
public import Libssz.Eip8526.Proofs.MixIn
public import EthLib.Serialization.Proofs.Ssz.Codec.LengthBinding
import all Aeneas.Std.SliceDef
import all Aeneas.Data.ListN
import all Aeneas.Std.String
import all EthLib.Serialization.Ssz.Error
@[expose] public section

/-!
# The derived unions: `Pair` and `MaybeU16`

`Pair` is an EIP-8016 `CompatibleUnion({1: One, 2: Two})`: its root is EthLib's
`hashTreeRoot8526`, and its binding follows from `hashTreeRoot8526_binding`, like the containers.

`MaybeU16` is an ordinary `Union[None, uint16]`, which `hashTreeRoot8526` (over `Desc`) does not
have: its root is EthLib's `hashTreeRootWithHash` over `TaggedDesc`. Its binding is proven here
directly: the root hashes one 80-byte message (`maybeMessage`), the root of the option and the
selector word, and that message determines the value. So two values with the same root are equal,
or their two messages are an 80-byte `shake256_320` collision.
-/

open Aeneas Aeneas.Std Result
open libssz_eip8526
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Eip8526

/-! ## `One` and `Two` -/

theorem oneV_inj (a b : verif_example_8526.One) (h : oneV a = oneV b) : a = b := by
  obtain ⟨x⟩ := a; obtain ⟨y⟩ := b
  simp only [oneV, Value.seq.injEq, List.cons.injEq, and_true] at h
  rw [uV_inj h]

theorem twoV_inj (a b : verif_example_8526.Two) (h : twoV a = twoV b) : a = b := by
  obtain ⟨x, y⟩ := a; obtain ⟨x', y'⟩ := b
  simp only [twoV, Value.seq.injEq, List.cons.injEq, and_true] at h
  rw [uV_inj h.1, uV_inj h.2]

theorem fits_One (o : verif_example_8526.One) : Fits oneDesc (oneV o) :=
  .progressiveContainer (by simp) (by
    intro q hq; simp at hq; subst hq
    exact fits_uV 8 (by simp [UScalarTy.numBits]) _)

theorem fits_Two (t : verif_example_8526.Two) : Fits twoDesc (twoV t) :=
  .progressiveContainer (by simp) (by
    intro q hq; simp at hq
    rcases hq with rfl | rfl <;> exact fits_uV 8 (by simp [UScalarTy.numBits]) _)

/-- **Binding of `One`.** -/
theorem verif_example_8526.One.binding {a b : verif_example_8526.One} {root : Node}
    (ha : hashOne a = ok (.Ok root)) (hb : hashOne b = ok (.Ok root)) :
    a = b ∨ Collides40 oneDesc (oneV a) (oneV b) :=
  binding_of_total verif_example_8526.One.hash_tree_root_40.spec oneV_inj one_wf fits_One ha hb

/-- **Binding of `Two`.** -/
theorem verif_example_8526.Two.binding {a b : verif_example_8526.Two} {root : Node}
    (ha : hashTwo a = ok (.Ok root)) (hb : hashTwo b = ok (.Ok root)) :
    a = b ∨ Collides40 twoDesc (twoV a) (twoV b) :=
  binding_of_total verif_example_8526.Two.hash_tree_root_40.spec twoV_inj two_wf fits_Two ha hb

/-! ## `Pair` -/

/-- A compatible-union selector mixed into a node, in EthLib. -/
theorem mixInSelector40_node (n : Node) (sel : Nat) :
    Eip8526.mixInSelector40 (bytes n.val) sel =
      (do let w ← Eip8526.selectorWord40 sel; return Eip8526.mixIn40 (bytes n.val) w) := by
  simp [Eip8526.mixInSelector40, Eip8526.checkChunk40, Bind.bind, Except.bind, Pure.pure,
    Except.pure]

/-- EthLib's root of a `Pair` holding an option of root `r`, under selector word `w`. -/
theorem htr_pair_ok {r w : Bytes} {sel : Nat} {option : Desc} {data : Value}
    (hopt : lookupOption [1, 2] [oneDesc, twoDesc] sel = .ok option)
    (hnest : option.nesting = 2)
    (hr : Eip8526.hashTreeRoot8526 option data = .ok r)
    (hw : Eip8526.selectorWord40 sel = .ok w) :
    Eip8526.hashTreeRoot8526 pairDesc (.union sel data) = .ok (Eip8526.mixIn40 r w) := by
  rw [htr_pair hopt hnest hr hw, merkleizeBoundedUnchecked40_one]
  rfl

/-- The option of a `Pair` with its selector: the inner root, then `mix_in_selector_40`. -/
private theorem pair_option {inner : Node} {sel : Std.U8} {option : Desc} {data : Value}
    (hsel : 1 ≤ sel.val ∧ sel.val ≤ 127)
    (hopt : lookupOption [1, 2] [oneDesc, twoDesc] sel.val = .ok option)
    (hnest : option.nesting = 2)
    (hinner : Eip8526.hashTreeRoot8526 option data = .ok (bytes inner.val)) :
    merkle8526.mix_in_selector_40 inner sel ⦃ r => ∃ root, r = .Ok root ∧
      Eip8526.hashTreeRoot8526 pairDesc (.union sel.val data) = .ok (bytes root.val) ⦄ := by
  apply WP.spec_mono (merkle8526.mix_in_selector_40.spec inner sel)
  rintro r ⟨hagree, herr⟩
  cases r with
  | Err e => have := (herr e).mp rfl; omega
  | Ok out =>
    refine ⟨out, rfl, ?_⟩
    simp only [Agrees40, mixInSelector40_node] at hagree
    cases hw : Eip8526.selectorWord40 sel.val with
    | error _ => rw [hw] at hagree; cases hagree
    | ok w =>
      rw [hw] at hagree
      have hout : Except.ok (Eip8526.mixIn40 (bytes inner.val) w) =
          (Except.ok (bytes out.val) : Except Err Bytes) := hagree
      rw [htr_pair_ok hopt hnest hinner hw, hout]

/-- **`Pair`**: the root of the option held, with its selector mixed in (EIP-8016). -/
@[step]
theorem verif_example_8526.Pair.hash_tree_root_40.spec (p : verif_example_8526.Pair) :
    verif_example_8526.Pair.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40 p
      ⦃ r => ∃ root, r = .Ok root ∧
        Eip8526.hashTreeRoot8526 pairDesc (pairV p) = .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.Pair.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
  rw [validate_Pair]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases p with
  | One o =>
    step with verif_example_8526.One.hash_tree_root_40.spec as ⟨ r1, n, hr1, hn ⟩
    subst hr1
    simp only [bind_ok]
    exact pair_option (by decide) rfl rfl hn
  | Two t =>
    step with verif_example_8526.Two.hash_tree_root_40.spec as ⟨ r1, n, hr1, hn ⟩
    subst hr1
    simp only [bind_ok]
    exact pair_option (by decide) rfl rfl hn

/-- **Binding of `Pair`.** -/
theorem verif_example_8526.Pair.binding {a b : verif_example_8526.Pair} {root : Node}
    (ha : hashPair a = ok (.Ok root)) (hb : hashPair b = ok (.Ok root)) :
    a = b ∨ Collides40 pairDesc (pairV a) (pairV b) :=
  binding_of_total verif_example_8526.Pair.hash_tree_root_40.spec pairV_inj pair_wf fits_Pair
    ha hb

/-! ## `MaybeU16` -/

/-- `MaybeU16` as a `Value`: the unit option under selector 0, the `uint16` under 1. -/
def maybeV : verif_example_8526.MaybeU16 → Value
  | .None => .union 0 (.seq [])
  | .Some v => .union 1 (uV v)

/-- An ordinary-union selector mixed into a node, in EthLib. -/
theorem mixInUnionSelector40_node (n : Node) (sel : Nat) (hs : sel ≤ 127) :
    Eip8526.mixInUnionSelector40 (bytes n.val) sel =
      (do let w ← Eip8526.lengthWord40 sel; return Eip8526.mixIn40 (bytes n.val) w) := by
  have : ¬ maxSelector < sel := by simp [maxSelector]; omega
  simp [Eip8526.mixInUnionSelector40, Eip8526.unionSelectorWord40, Eip8526.checkChunk40, this,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The selector word of an ordinary union: the selector as a little-endian `uint256`, then 8 zero
bytes. -/
def unionWord (sel : Nat) : Bytes := Eip8526.extendWord40 (uintBytes 32 sel)

theorem lengthWord40_small (sel : Nat) (hs : sel < 2 ^ 256) :
    Eip8526.lengthWord40 sel = .ok (unionWord sel) := by
  have : ¬ 2 ^ bitsPerChunk ≤ sel := by simp [bitsPerChunk, bytesPerChunk]; omega
  simp [Eip8526.lengthWord40, lengthWord, this, unionWord, bytesPerChunk, Functor.map, Except.map,
    Pure.pure, Except.pure]

/-- The root of the option a `MaybeU16` holds: the zero node, or the padded `uint16`. -/
def maybeInner : verif_example_8526.MaybeU16 → Bytes
  | .None => Eip8526.zeroChunk40
  | .Some v => uintBytes 2 v.val ++ ⟨Array.replicate 38 0⟩

def maybeSel : verif_example_8526.MaybeU16 → Nat
  | .None => 0
  | .Some _ => 1

/-- The 80-byte message the root of a `MaybeU16` hashes. -/
def maybeMessage (m : verif_example_8526.MaybeU16) : Bytes :=
  maybeInner m ++ unionWord (maybeSel m)

/-- EthLib's root of a `MaybeU16`: `shake256_320` of its message. -/
theorem maybe_root (m : verif_example_8526.MaybeU16) :
    Eip8526.hashTreeRootWithHash maybeDesc (maybeV m) =
      .ok (Eip8526.shake256_320 (maybeMessage m)) := by
  cases m with
  | None =>
    rw [maybeV, htr_maybe_none, lengthWord40_small 0 (by decide)]
    rfl
  | Some v =>
    have hv : v.val < 2 ^ (8 * 2) := by have := v.hBounds; simpa [UScalarTy.numBits] using this
    rw [maybeV, uV, htr_maybe_some (hashTreeRoot8526_uint 2 v.val (by decide) hv),
      lengthWord40_small 1 (by decide)]
    rfl

/-- **`MaybeU16`**: the root of the option held, with its selector mixed in. -/
@[step]
theorem verif_example_8526.MaybeU16.hash_tree_root_40.spec (m : verif_example_8526.MaybeU16) :
    verif_example_8526.MaybeU16.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40 m
      ⦃ r => ∃ root, r = .Ok root ∧
        Eip8526.hashTreeRootWithHash maybeDesc (maybeV m) = .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.MaybeU16.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
  rw [validate_MaybeU16]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases m with
  | None =>
    apply WP.spec_mono (merkle8526.mix_in_union_selector_40.spec merkle8526.ZERO_NODE_40 0#u8)
    rintro r ⟨hagree, herr⟩
    cases r with
    | Err e => have := (herr e).mp rfl; simp at this
    | Ok out =>
      refine ⟨out, rfl, ?_⟩
      simp only [Agrees40] at hagree
      rw [show (0#u8).val = 0 from rfl,
        mixInUnionSelector40_node merkle8526.ZERO_NODE_40 0 (by decide),
        lengthWord40_small 0 (by decide), bytes_zero_node] at hagree
      rw [maybe_root]
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hagree
      rw [← hagree]
      rfl
  | Some v =>
    step as ⟨ r1, n, hr1, hn ⟩
    subst hr1
    simp only [bind_ok]
    apply WP.spec_mono (merkle8526.mix_in_union_selector_40.spec n 1#u8)
    rintro r ⟨hagree, herr⟩
    cases r with
    | Err e => have := (herr e).mp rfl; simp at this
    | Ok out =>
      refine ⟨out, rfl, ?_⟩
      have hv : v.val < 2 ^ (8 * 2) := by have := v.hBounds; simpa [UScalarTy.numBits] using this
      rw [hashTreeRoot8526_uint 2 v.val (by decide) hv, Except.ok.injEq] at hn
      simp only [Agrees40] at hagree
      rw [show (1#u8).val = 1 from rfl, mixInUnionSelector40_node n 1 (by decide),
        lengthWord40_small 1 (by decide)] at hagree
      rw [maybe_root]
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hagree
      rw [← hagree, ← hn]
      rfl

theorem maybeInner_size (m : verif_example_8526.MaybeU16) : (maybeInner m).size = 40 := by
  cases m with
  | None => rfl
  | Some v => simp [maybeInner, uintBytes_size]

theorem unionWord_size (sel : Nat) : (unionWord sel).size = 40 := by
  rw [unionWord, Eip8526.extendWord40, ByteArray.size_append, uintBytes_size]
  rfl

theorem maybeMessage_size (m : verif_example_8526.MaybeU16) : (maybeMessage m).size = 80 := by
  rw [maybeMessage, ByteArray.size_append, maybeInner_size, unionWord_size]

/-- Equal halves from equal concatenations whose first halves have the same size. -/
private theorem append_halves {a b c d : Bytes} (hac : a.size = c.size)
    (h : a ++ b = c ++ d) : a = c ∧ b = d := by
  have hl := congrArg (fun x : Bytes => x.data.toList) h
  simp only [ByteArray.data_append, Array.toList_append] at hl
  obtain ⟨h1, h2⟩ := List.append_inj hl (by rw [Array.length_toList, Array.length_toList]; exact hac)
  exact ⟨ByteArray.ext (Array.ext' h1), ByteArray.ext (Array.ext' h2)⟩

/-- The message determines the value. -/
theorem maybeMessage_inj {m₁ m₂ : verif_example_8526.MaybeU16}
    (h : maybeMessage m₁ = maybeMessage m₂) : m₁ = m₂ := by
  obtain ⟨hi, hw⟩ := append_halves (by rw [maybeInner_size, maybeInner_size]) h
  have w01 : unionWord 0 ≠ unionWord 1 := by decide +kernel
  cases m₁ with
  | None =>
    cases m₂ with
    | None => rfl
    | Some _ => exact absurd hw w01
  | Some v =>
    cases m₂ with
    | None => exact absurd hw.symm w01
    | Some v' =>
      have hv : v.val < 2 ^ (8 * 2) := by have := v.hBounds; simpa [UScalarTy.numBits] using this
      have hv' : v'.val < 2 ^ (8 * 2) := by
        have := v'.hBounds; simpa [UScalarTy.numBits] using this
      simp only [maybeInner] at hi
      have hu := (append_halves (by simp [uintBytes_size]) hi).1
      rw [UScalar.eq_of_val_eq (uintBytes_injective hv hv' hu)]

/-- **Binding of `MaybeU16`.** Two values with the same root are equal, or their two 80-byte
messages are distinct inputs of `shake256_320` with the same output. -/
theorem verif_example_8526.MaybeU16.binding {m₁ m₂ : verif_example_8526.MaybeU16} {root : Node}
    (h₁ : hashMaybe m₁ = ok (.Ok root)) (h₂ : hashMaybe m₂ = ok (.Ok root)) :
    m₁ = m₂ ∨ Eip8526.MessageCollision40 (maybeMessage m₁) (maybeMessage m₂) := by
  have digest : ∀ m, hashMaybe m = ok (.Ok root) →
      Eip8526.shake256_320 (maybeMessage m) = bytes root.val := by
    intro m hm
    have h := verif_example_8526.MaybeU16.hash_tree_root_40.spec m
    unfold hashMaybe at hm
    rw [hm, WP.spec_ok] at h
    obtain ⟨r, hr, hh⟩ := h
    cases hr
    rw [maybe_root, Except.ok.injEq] at hh
    exact hh
  by_cases heq : maybeMessage m₁ = maybeMessage m₂
  · exact .inl (maybeMessage_inj heq)
  · exact .inr ⟨maybeMessage_size m₁, maybeMessage_size m₂, heq,
      (digest m₁ h₁).trans (digest m₂ h₂).symm⟩

end Libssz.Eip8526
