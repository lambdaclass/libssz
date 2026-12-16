module
public import Libssz.Eip8526.Proofs.Tree
public import Libssz.Eip8526.Proofs.Proof
public import Libssz.Eip8526.Proofs.Pack
public import Libssz.Eip8526.Proofs.SpecRoots
import all Aeneas.Std.SliceDef
import all Aeneas.Data.ListN
import all Aeneas.Std.String
import all EthLib.Serialization.Ssz.Error
@[expose] public section

/-!
# The roots of the examples, and their binding

`crates/ssz-merkle/src/verif_example_8526.rs` fixes the types of the EIP's test vectors A to G
and of more examples, and has `#[derive(HashTreeRoot40)]` generate containers and unions. For
each, the root the Rust code computes is EthLib's `hashTreeRoot8526` of the same value
(`hashTreeRootWithHash` for the ordinary union), through the theorems of the other files and
the EthLib-side computations of `SpecRoots.lean`.

The derived roots start with `Schema40::validate` of the type's schema, whose model the kernel
evaluates here (`validate_*`); the `active_fields` words are constants the derive computes,
compared here with EthLib's (`activeFields_*`).

**Binding.** Each `*.binding` theorem composes a root theorem with EthLib's
`hashTreeRoot8526_binding`: two values with the same Rust root are equal, or `Collides40` gives
two distinct 80-byte inputs of `shake256_320` with the same output in their commitment trees.
`*V` are the encodings of the Rust values into EthLib's `Value`; they are injective, so equal
`Value`s are equal Rust values.
-/

open Aeneas Aeneas.Std Result
open libssz_eip8526
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Eip8526

/-! ## Helpers -/

theorem merkleizeBoundedUnchecked40_none (c : Array Bytes) :
    Eip8526.merkleizeBoundedUnchecked40 c none = Eip8526.merkleizeBoundedUnchecked40 c (some c.size) := by
  simp [Eip8526.merkleizeBoundedUnchecked40, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem agrees40_ok {r : core.result.Result Node merkle8526.Merkle40Error} {s : Except Err Bytes}
    {x : Bytes} (h : Agrees40 r s) (hs : s = .ok x) : ∃ root, r = .Ok root ∧ x = bytes root.val := by
  subst hs
  cases r with
  | Ok n => exact ⟨n, rfl, by simpa [Agrees40] using h⟩
  | Err e => obtain ⟨_, h⟩ := h; cases h

theorem merkleizeBoundedUnchecked40_one (x : Bytes) :
    Eip8526.merkleizeBoundedUnchecked40 #[x] (some 1) = .ok x := by
  simp [Eip8526.merkleizeBoundedUnchecked40, Bind.bind, Except.bind, Pure.pure, Except.pure,
    depthFor, Eip8526.subtreeAt40]

/-- A root theorem gives binding: two values in its domain with the same Rust root are equal, or
their commitment trees give an 80-byte collision. -/
theorem binding_of_spec {α : Type}
    {f : α → Result (core.result.Result Node merkle8526.Merkle40Error)}
    {shape : Desc} {toV : α → Value} {dom : α → Prop}
    (spec : ∀ x, f x ⦃ r => (dom x → ∃ root, r = .Ok root ∧
        Eip8526.hashTreeRoot8526 shape (toV x) = .ok (bytes root.val)) ∧
      (¬ dom x → ∃ e, r = .Err e) ⦄)
    (inj : ∀ x y, toV x = toV y → x = y) (wf : shape.wellFormed = .ok ())
    (fits : ∀ x, dom x → Fits shape (toV x))
    {x y : α} {root : Node} (hx : f x = ok (.Ok root)) (hy : f y = ok (.Ok root)) :
    x = y ∨ Collides40 shape (toV x) (toV y) := by
  have root_of : ∀ z, f z = ok (.Ok root) →
      dom z ∧ Eip8526.hashTreeRoot8526 shape (toV z) = .ok (bytes root.val) := by
    intro z hz
    have h := spec z
    rw [hz, WP.spec_ok] at h
    by_cases hd : dom z
    · obtain ⟨r, hr, hh⟩ := h.1 hd
      cases hr
      exact ⟨hd, hh⟩
    · obtain ⟨e, he⟩ := h.2 hd
      cases he
  obtain ⟨dx, hx'⟩ := root_of x hx
  obtain ⟨dy, hy'⟩ := root_of y hy
  exact binding_transfer inj wf (fits x dx) (fits y dy) hx' hy'

/-- `binding_of_spec` for a root that never fails. -/
theorem binding_of_total {α : Type}
    {f : α → Result (core.result.Result Node merkle8526.Merkle40Error)}
    {shape : Desc} {toV : α → Value}
    (spec : ∀ x, f x ⦃ r => ∃ root, r = .Ok root ∧
        Eip8526.hashTreeRoot8526 shape (toV x) = .ok (bytes root.val) ⦄)
    (inj : ∀ x y, toV x = toV y → x = y) (wf : shape.wellFormed = .ok ())
    (fits : ∀ x, Fits shape (toV x))
    {x y : α} {root : Node} (hx : f x = ok (.Ok root)) (hy : f y = ok (.Ok root)) :
    x = y ∨ Collides40 shape (toV x) (toV y) :=
  binding_of_spec (dom := fun _ => True)
    (fun z => WP.spec_mono (spec z) fun _ h => ⟨fun _ => h, fun hn => absurd trivial hn⟩)
    inj wf (fun z _ => fits z) hx hy

/-! ## `validate` on the schemas of the derived types -/

/-- Whether the model of `validate` accepts, as a `Bool` the kernel evaluates. -/
def validateOk (s : merkle8526.schema.Schema40) : Bool :=
  match Libssz.Eip8526.SchemaModel.validate s with
  | .Ok () => true
  | .Err _ => false

theorem validate_eq_ok {s : merkle8526.schema.Schema40} (h : validateOk s = true) :
    merkle8526.schema.Schema40.validate s = ok (.Ok ()) := by
  unfold validateOk at h
  show ok (Libssz.Eip8526.SchemaModel.validate s) = _
  split at h <;> simp_all

theorem validate_E :
    merkle8526.schema.Schema40.validate
      verif_example_8526.E.Insts.Libssz_merkleMerkle8526SchemaSszSchema40.SCHEMA_40 =
      ok (.Ok ()) := validate_eq_ok (by decide +kernel)

theorem validate_Square :
    merkle8526.schema.Schema40.validate
      verif_example_8526.Square.Insts.Libssz_merkleMerkle8526SchemaSszSchema40.SCHEMA_40 =
      ok (.Ok ()) := validate_eq_ok (by decide +kernel)

theorem validate_One :
    merkle8526.schema.Schema40.validate
      verif_example_8526.One.Insts.Libssz_merkleMerkle8526SchemaSszSchema40.SCHEMA_40 =
      ok (.Ok ()) := validate_eq_ok (by decide +kernel)

theorem validate_Two :
    merkle8526.schema.Schema40.validate
      verif_example_8526.Two.Insts.Libssz_merkleMerkle8526SchemaSszSchema40.SCHEMA_40 =
      ok (.Ok ()) := validate_eq_ok (by decide +kernel)

theorem validate_Pair :
    merkle8526.schema.Schema40.validate
      verif_example_8526.Pair.Insts.Libssz_merkleMerkle8526SchemaSszSchema40.SCHEMA_40 =
      ok (.Ok ()) := validate_eq_ok (by decide +kernel)

theorem validate_MaybeU16 :
    merkle8526.schema.Schema40.validate
      verif_example_8526.MaybeU16.Insts.Libssz_merkleMerkle8526SchemaSszSchema40.SCHEMA_40 =
      ok (.Ok ()) := validate_eq_ok (by decide +kernel)

/-! ## The `active_fields` words the derive writes as constants -/

/-- Whether an EthLib result is the given bytes, as a `Bool` the kernel evaluates. -/
def okEq (r : Except Err Bytes) (x : Bytes) : Bool :=
  match r with
  | .ok w => w == x
  | .error _ => false

theorem eq_of_okEq {r : Except Err Bytes} {x : Bytes} (h : okEq r x = true) : r = .ok x := by
  cases r <;> simp_all [okEq]

theorem activeFields_Square :
    Eip8526.activeFieldsWord40 [true, false, true] =
      .ok (bytes verif_example_8526.HashTreeRoot40Square.hash_tree_root_40.ACTIVE_FIELDS.val) :=
  eq_of_okEq (by decide +kernel)

theorem activeFields_One :
    Eip8526.activeFieldsWord40 [true] =
      .ok (bytes verif_example_8526.HashTreeRoot40One.hash_tree_root_40.ACTIVE_FIELDS.val) :=
  eq_of_okEq (by decide +kernel)

theorem activeFields_Two :
    Eip8526.activeFieldsWord40 [true, true] =
      .ok (bytes verif_example_8526.HashTreeRoot40Two.hash_tree_root_40.ACTIVE_FIELDS.val) :=
  eq_of_okEq (by decide +kernel)

/-! ## Rust values as EthLib values -/

/-- A `u64` slot as a `Value`. -/
def u64V (x : Std.U64) : Value := .uint x.val

theorem u64V_inj {x y : Std.U64} (h : u64V x = u64V y) : x = y := by
  unfold u64V at h; injection h with h; exact UScalar.eq_of_val_eq h

theorem fits_u64 (x : Std.U64) : Fits (.uint 8) (u64V x) :=
  .uint (by have := x.hBounds; simpa [UScalarTy.numBits] using this)

theorem map_inj {α : Type} {f : α → Value} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l m : List α}, l.map f = m.map f → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: m, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a b h.1, map_inj hf h.2]

/-- Vector A as a `Value`. -/
def vecAV (v : Array Std.U64 6#usize) : Value := .seq (v.val.map u64V)

theorem vecAV_inj (v w : Array Std.U64 6#usize) (h : vecAV v = vecAV w) : v = w := by
  unfold vecAV at h
  injection h with h
  exact Aeneas.Std.Array.ext v w (map_inj (fun _ _ => u64V_inj) h)

theorem fits_vecA (v : Array Std.U64 6#usize) : Fits (.vector (.uint 8) 6) (vecAV v) := by
  refine .vector (by simp) ?_
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact fits_u64 y


/-- A `uint` slot of any width as a `Value`. -/
def uV {ty : UScalarTy} (x : UScalar ty) : Value := .uint x.val

theorem uV_inj {ty : UScalarTy} {x y : UScalar ty} (h : uV x = uV y) : x = y := by
  unfold uV at h; injection h with h; exact UScalar.eq_of_val_eq h

theorem fits_uV {ty : UScalarTy} (w : Nat) (hw : ty.numBits = 8 * w) (x : UScalar ty) :
    Fits (.uint w) (uV x) :=
  .uint (by have := x.hBounds; rw [hw] at this; exact this)

/-- Vector B (`uint128`, 5) as a `Value`. -/
def vecBV (v : Array Std.U128 5#usize) : Value := .seq (v.val.map uV)

theorem vecBV_inj (v w : Array Std.U128 5#usize) (h : vecBV v = vecBV w) : v = w := by
  unfold vecBV at h; injection h with h
  exact Aeneas.Std.Array.ext v w (map_inj (fun _ _ => uV_inj) h)

theorem fits_vecB (v : Array Std.U128 5#usize) : Fits (.vector (.uint 16) 5) (vecBV v) := by
  refine .vector (by simp) ?_
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact fits_uV 16 (by simp [UScalarTy.numBits]) y

/-- A slice of `u64` as a sequence `Value` (list F, progressive list). -/
def u64sV (s : Slice Std.U64) : Value := .seq (s.val.map uV)

theorem u64sV_inj (s t : Slice Std.U64) (h : u64sV s = u64sV t) : s = t := by
  unfold u64sV at h; injection h with h
  exact Slice.ext s t (map_inj (fun _ _ => uV_inj) h)

theorem fits_listF (s : Slice Std.U64) (h : s.length ≤ 9) : Fits (.list (.uint 8) 9) (u64sV s) := by
  refine .list (by simpa [u64sV] using h) ?_
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact fits_uV 8 (by simp [UScalarTy.numBits]) y

theorem fits_plist (s : Slice Std.U64) : Fits (.progressiveList (.uint 8) none) (u64sV s) := by
  refine .progressiveList (by simp [withinBound]) ?_
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact fits_uV 8 (by simp [UScalarTy.numBits]) y

/-- `E` as a `Value`. -/
def eV (e : verif_example_8526.E) : Value := .seq [uV e.x]

theorem eV_inj (a b : verif_example_8526.E) (h : eV a = eV b) : a = b := by
  obtain ⟨x⟩ := a; obtain ⟨y⟩ := b
  simp only [eV, Value.seq.injEq, List.cons.injEq, and_true] at h
  rw [uV_inj h]

theorem fits_E (e : verif_example_8526.E) : Fits (.container ["x"] [.uint 8]) (eV e) :=
  .container (by simp) (by
    intro p hp; simp at hp; subst hp
    exact fits_uV 8 (by simp [UScalarTy.numBits]) _)

/-- `Square` as a `Value`. -/
def squareV (q : verif_example_8526.Square) : Value := .seq [uV q.side, uV q.color]

theorem squareV_inj (a b : verif_example_8526.Square) (h : squareV a = squareV b) : a = b := by
  obtain ⟨s, c⟩ := a; obtain ⟨s', c'⟩ := b
  simp only [squareV, Value.seq.injEq, List.cons.injEq, and_true] at h
  rw [uV_inj h.1, uV_inj h.2]

theorem fits_Square (q : verif_example_8526.Square) : Fits squareDesc (squareV q) :=
  .progressiveContainer (by simp) (by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl
    · exact fits_uV 2 (by simp [UScalarTy.numBits]) _
    · exact fits_uV 1 (by simp [UScalarTy.numBits]) _)

/-- `One` and `Two` as `Value`s. -/
def oneV (o : verif_example_8526.One) : Value := .seq [uV o.a]
def twoV (t : verif_example_8526.Two) : Value := .seq [uV t.a, uV t.b]

/-- `Pair` as a `Value`: the option under its selector. -/
def pairV : verif_example_8526.Pair → Value
  | .One o => .union 1 (oneV o)
  | .Two t => .union 2 (twoV t)

theorem pairV_inj (a b : verif_example_8526.Pair) (h : pairV a = pairV b) : a = b := by
  cases a with
  | One o =>
    cases b with
    | One o' =>
      obtain ⟨x⟩ := o; obtain ⟨y⟩ := o'
      simp only [pairV, oneV, Value.union.injEq, Value.seq.injEq, List.cons.injEq, and_true,
        true_and] at h
      rw [uV_inj h]
    | Two _ => simp [pairV] at h
  | Two t =>
    cases b with
    | One _ => simp [pairV] at h
    | Two t' =>
      obtain ⟨x, y⟩ := t; obtain ⟨x', y'⟩ := t'
      simp only [pairV, twoV, Value.union.injEq, Value.seq.injEq, List.cons.injEq, and_true,
        true_and] at h
      rw [uV_inj h.1, uV_inj h.2]

theorem fits_Pair (p : verif_example_8526.Pair) : Fits pairDesc (pairV p) := by
  cases p with
  | One o =>
    refine .compatibleUnion (option := oneDesc) (by decide) rfl ?_
    exact .progressiveContainer (by simp) (by
      intro q hq; simp at hq; subst hq
      exact fits_uV 8 (by simp [UScalarTy.numBits]) _)
  | Two t =>
    refine .compatibleUnion (option := twoDesc) (by decide) rfl ?_
    exact .progressiveContainer (by simp) (by
      intro q hq; simp at hq
      rcases hq with rfl | rfl <;> exact fits_uV 8 (by simp [UScalarTy.numBits]) _)


/-! ## The Merkle-branch verifier of the examples -/

/-- **`verify_merkle_proof`** (the examples' entry point) is EthLib's `verifyMerkleProof40`. -/
@[step]
theorem verif_example_8526.verify_merkle_proof.spec (leaf : Node) (proof : Slice Node)
    (index : Std.U64) (root : Node) :
    verif_example_8526.verify_merkle_proof leaf proof index root ⦃ r =>
      (match r with
        | .Ok b => Eip8526.verifyMerkleProof40 (bytes leaf.val)
            (proof.val.map fun n => bytes n.val) index.val (bytes root.val) = .ok b
        | .Err _ => ∃ e, Eip8526.verifyMerkleProof40 (bytes leaf.val)
            (proof.val.map fun n => bytes n.val) index.val (bytes root.val) = .error e) ∧
      (index.val = 0 → r = .Err .InvalidGeneralizedIndex) ∧
      (index.val ≠ 0 → proof.length ≠ Nat.log2 index.val →
        r = .Err .ProofLengthMismatch) ⦄ := by
  unfold verif_example_8526.verify_merkle_proof
  exact merkle8526.proof.verify_merkle_proof_40.spec leaf proof index root

/-- **Binding of `verify_merkle_proof`**: two different branches that both verify for the same
index and root give two distinct 80-byte inputs of `shake256_320` with the same output. -/
theorem verif_example_8526.verify_merkle_proof.binding {leaf₁ leaf₂ root : Node}
    {proof₁ proof₂ : Slice Node} {index : Std.U64}
    (h₁ : verif_example_8526.verify_merkle_proof leaf₁ proof₁ index root = ok (.Ok true))
    (h₂ : verif_example_8526.verify_merkle_proof leaf₂ proof₂ index root = ok (.Ok true))
    (hdiff : leaf₁ ≠ leaf₂ ∨ proof₁.val ≠ proof₂.val) :
    ∃ a b,
      Eip8526.findMessageCollision40
        ((Eip8526.climbTree40 ⟨0, index.val >>> 0⟩ (.leaf (bytes leaf₁.val))
          (proof₁.val.map fun n => bytes n.val)).messages Eip8526.shake256_320)
        ((Eip8526.climbTree40 ⟨0, index.val >>> 0⟩ (.leaf (bytes leaf₂.val))
          (proof₂.val.map fun n => bytes n.val)).messages Eip8526.shake256_320) = some (a, b) ∧
      a.size = 80 ∧ b.size = 80 ∧ a ≠ b ∧
      Eip8526.shake256_320 a = Eip8526.shake256_320 b :=
  merkle8526.proof.verify_merkle_proof_40.binding h₁ h₂ hdiff


/-! ## The derived containers -/

section
open verif_example_8526
/-- The derived roots, by shorter names. -/
abbrev hashE := E.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
abbrev hashSquare := Square.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
abbrev hashOne := One.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
abbrev hashTwo := Two.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
abbrev hashPair := Pair.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
abbrev hashMaybe := MaybeU16.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
end

/-- The checks of `merkleizeBounded40` pass on 40-byte nodes. -/
theorem checkChunks40_nodes (l : List Node) :
    Eip8526.checkChunks40 (l.map fun n => bytes n.val) = .ok () := by
  induction l with
  | nil => rfl
  | cons n t ih =>
    simp only [List.map_cons, Eip8526.checkChunks40, Eip8526.checkChunk40, bytes_node_size]
    simp [ih, Bind.bind, Except.bind]

/-- `merkleizeBounded40` on nodes is the unchecked tree. -/
theorem merkleizeBounded40_nodes (l : List Node) (limit : Option Nat) :
    Eip8526.merkleizeBounded40 (chunksOf l) limit =
      Eip8526.merkleizeBoundedUnchecked40 (chunksOf l) limit := by
  have h := checkChunks40_nodes l
  simp only [Eip8526.merkleizeBounded40, chunksOf, List.toList_toArray, h]
  rfl

/-- `merkleizeProgressive40` on nodes is the unchecked tree. -/
theorem merkleizeProgressive40_nodes (l : List Node) :
    Eip8526.merkleizeProgressive40 (chunksOf l).toList =
      .ok (Eip8526.merkleizeProgressiveUnchecked40 (chunksOf l).toList) := by
  have h := checkChunks40_nodes l
  simp only [Eip8526.merkleizeProgressive40, chunksOf, List.toList_toArray, h]
  rfl

/-- **`E`** (vector E of the EIP): the root of `Container(x: uint64)`. -/
@[step]
theorem verif_example_8526.E.hash_tree_root_40.spec (e : verif_example_8526.E) :
    verif_example_8526.E.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40 e
      ⦃ r => ∃ root, r = .Ok root ∧
        Eip8526.hashTreeRoot8526 (.container ["x"] [.uint 8]) (eV e) = .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.E.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
  rw [validate_E]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  step as ⟨ r1, n, hr1, hn ⟩
  subst hr1
  simp only [bind_ok, Array.to_slice_mut, lift]
  step with merkle8526.merkleize_in_place_40.spec as ⟨ r2, rest, hagree, _, _ ⟩
  have hval : (Array.make 1#usize [n] (by simp)).to_slice.val = [n] := by
    simp [Array.to_slice, Array.make]
  have hc : chunksOf [n] = #[bytes n.val] := rfl
  rw [hval] at hagree
  simp only [Option.map_none] at hagree
  rw [merkleizeBounded40_nodes, hc, merkleizeBoundedUnchecked40_none,
    show (#[bytes n.val] : Array Bytes).size = 1 from rfl,
    merkleizeBoundedUnchecked40_one] at hagree
  obtain ⟨root, hr, hx⟩ := agrees40_ok hagree rfl
  refine ⟨root, hr, ?_⟩
  rw [eV, uV, htr_containerE hn, merkleizeBoundedUnchecked40_one, hx]


/-- **Binding of `E`.** -/
theorem verif_example_8526.E.binding {a b : verif_example_8526.E} {root : Node}
    (ha : hashE a = ok (.Ok root)) (hb : hashE b = ok (.Ok root)) :
    a = b ∨ Collides40 (.container ["x"] [.uint 8]) (eV a) (eV b) :=
  binding_of_total verif_example_8526.E.hash_tree_root_40.spec eV_inj containerE_wf fits_E ha hb

/-- The `hash_pair` method of the hasher is `combine40`. -/
@[step]
theorem merkle8526.Shake256_320Hasher.hash_pair.spec (h : merkle8526.Shake256_320Hasher)
    (a b : Node) :
    merkle8526.Shake256_320Hasher.hash_pair h a b ⦃ r =>
      bytes r.val = Eip8526.combine40 (bytes a.val) (bytes b.val) ⦄ := by
  unfold merkle8526.Shake256_320Hasher.hash_pair
  exact merkle8526.hash_pair.spec a b

theorem bytes_repeat_zero : bytes (Array.repeat 40#usize 0#u8).val = Eip8526.zeroChunk40 := by
  decide +kernel

/-- The progressive tree of a few nodes, from the Rust result. -/
theorem progressive_root_of {nodes : List Node} {root : Node}
    (hagree : Agrees40 (.Ok root) (Eip8526.merkleizeProgressive40 (chunksOf nodes).toList)) :
    bytes root.val = Eip8526.merkleizeProgressiveUnchecked40 (nodes.map fun n => bytes n.val) := by
  rw [merkleizeProgressive40_nodes] at hagree
  simp only [Agrees40, Except.ok.injEq] at hagree
  rw [← hagree]; simp [chunksOf]

/-- **`Square`**: the progressive tree of the side, a zero node and the color, mixed with
`active_fields = [1, 0, 1]`. -/
@[step]
theorem verif_example_8526.Square.hash_tree_root_40.spec (q : verif_example_8526.Square) :
    verif_example_8526.Square.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40 q
      ⦃ r => ∃ root, r = .Ok root ∧
        Eip8526.hashTreeRoot8526 squareDesc (squareV q) = .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.Square.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
  rw [validate_Square]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  step as ⟨ r1, ns, hr1, hns ⟩
  subst hr1
  simp only [bind_ok]
  step as ⟨ r2, nc, hr2, hnc ⟩
  subst hr2
  simp only [bind_ok, Array.to_slice, lift]
  step with merkle8526.merkleize_progressive_40.spec as ⟨ r3, hagree, root3, hr3 ⟩
  subst hr3
  have hroot3 := progressive_root_of hagree
  simp only [bind_ok]
  step with merkle8526.Shake256_320Hasher.hash_pair.spec as ⟨ out, hout ⟩
  refine ⟨out, rfl, ?_⟩
  have hval : (Array.make 3#usize [ns, Array.repeat 40#usize 0#u8, nc] (by simp)).val =
      [ns, Array.repeat 40#usize 0#u8, nc] := by simp [Array.make]
  rw [Slice.from_val, hval] at hroot3
  simp only [List.map_cons, List.map_nil, bytes_repeat_zero] at hroot3
  rw [squareV, uV, uV, htr_square hns hnc activeFields_Square, hout, hroot3]
  rfl

/-- **`One`**: one field, `active_fields = [1]`. -/
@[step]
theorem verif_example_8526.One.hash_tree_root_40.spec (o : verif_example_8526.One) :
    verif_example_8526.One.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40 o
      ⦃ r => ∃ root, r = .Ok root ∧
        Eip8526.hashTreeRoot8526 oneDesc (oneV o) = .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.One.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
  rw [validate_One]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  step as ⟨ r1, na, hr1, hna ⟩
  subst hr1
  simp only [bind_ok, Array.to_slice, lift]
  step with merkle8526.merkleize_progressive_40.spec as ⟨ r3, hagree, root3, hr3 ⟩
  subst hr3
  have hroot3 := progressive_root_of hagree
  simp only [bind_ok]
  step with merkle8526.Shake256_320Hasher.hash_pair.spec as ⟨ out, hout ⟩
  refine ⟨out, rfl, ?_⟩
  have hval : (Array.make 1#usize [na] (by simp)).val = [na] := by simp [Array.make]
  rw [Slice.from_val, hval] at hroot3
  simp only [List.map_cons, List.map_nil] at hroot3
  rw [oneV, uV, htr_one hna activeFields_One, hout, hroot3]
  rfl

/-- **`Two`**: two fields, `active_fields = [1, 1]`. -/
@[step]
theorem verif_example_8526.Two.hash_tree_root_40.spec (t : verif_example_8526.Two) :
    verif_example_8526.Two.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40 t
      ⦃ r => ∃ root, r = .Ok root ∧
        Eip8526.hashTreeRoot8526 twoDesc (twoV t) = .ok (bytes root.val) ⦄ := by
  unfold verif_example_8526.Two.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
  rw [validate_Two]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  step as ⟨ r1, na, hr1, hna ⟩
  subst hr1
  simp only [bind_ok]
  step as ⟨ r2, nb, hr2, hnb ⟩
  subst hr2
  simp only [bind_ok, Array.to_slice, lift]
  step with merkle8526.merkleize_progressive_40.spec as ⟨ r3, hagree, root3, hr3 ⟩
  subst hr3
  have hroot3 := progressive_root_of hagree
  simp only [bind_ok]
  step with merkle8526.Shake256_320Hasher.hash_pair.spec as ⟨ out, hout ⟩
  refine ⟨out, rfl, ?_⟩
  have hval : (Array.make 2#usize [na, nb] (by simp)).val = [na, nb] := by simp [Array.make]
  rw [Slice.from_val, hval] at hroot3
  simp only [List.map_cons, List.map_nil] at hroot3
  rw [twoV, uV, uV, htr_two hna hnb activeFields_Two, hout, hroot3]
  rfl

/-- **Binding of `Square`.** -/
theorem verif_example_8526.Square.binding {a b : verif_example_8526.Square} {root : Node}
    (ha : hashSquare a = ok (.Ok root)) (hb : hashSquare b = ok (.Ok root)) :
    a = b ∨ Collides40 squareDesc (squareV a) (squareV b) :=
  binding_of_total verif_example_8526.Square.hash_tree_root_40.spec squareV_inj square_wf
    fits_Square ha hb

end Libssz.Eip8526
