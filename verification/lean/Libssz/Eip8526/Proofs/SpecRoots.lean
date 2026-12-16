module
public import Libssz.Eip8526.Proofs.Basic
@[expose] public section

/-!
# EIP-8526 roots in EthLib, for the types of the examples

What `hashTreeRoot8526` computes for the types of `verif_example_8526.rs`, written with the
pieces the Rust code is proven against: `packBasic40`, `packBytes40`, `packBits40`,
`merkleizeBoundedUnchecked40`, `merkleizeProgressiveUnchecked40`, `mixIn40` and the mix-in words.
These are statements about EthLib alone: `combine40` stays opaque, nothing here unfolds
SHAKE256.

Also here: every type of the examples is legal (`wellFormed`), and `binding_transfer`, which
turns EthLib's `hashTreeRoot8526_binding` into a statement about any injective encoding of Rust
values into `Value`.
-/

open Aeneas Aeneas.Std Result
open libssz_eip8526
open Libssz.Proofs (byte bytes)
open EthLib.Serialization.Ssz

namespace Libssz.Eip8526

/-- An explicit 80-byte SHAKE256/320 collision between the commitment trees of two values. -/
def Collides40 (shape : Desc) (left right : Value) : Prop :=
  ∃ leftTree rightTree,
    Eip8526.valueTree40 shape left = .ok leftTree ∧
    Eip8526.valueTree40 shape right = .ok rightTree ∧
    ∃ a b, Eip8526.findMessageCollision40 (leftTree.messages Eip8526.shake256_320)
        (rightTree.messages Eip8526.shake256_320) = some (a, b) ∧
      Eip8526.MessageCollision40 a b

/-- **Binding through an injective encoding.** Two values whose encodings fit a legal type and
have the same EIP-8526 root are equal, or their commitment trees give an 80-byte collision. -/
theorem binding_transfer {α : Type} {shape : Desc} {toV : α → Value}
    (inj : ∀ x y, toV x = toV y → x = y) (wf : shape.wellFormed = .ok ()) {x y : α}
    (fx : Fits shape (toV x)) (fy : Fits shape (toV y)) {root : Bytes}
    (hx : Eip8526.hashTreeRoot8526 shape (toV x) = .ok root)
    (hy : Eip8526.hashTreeRoot8526 shape (toV y) = .ok root) :
    x = y ∨ Collides40 shape (toV x) (toV y) := by
  rcases Eip8526.hashTreeRoot8526_binding wf fx fy hx hy with
    h | ⟨lt, rt, hl, hr, a, b, hf, _, _, ha, hb, hne, hd⟩
  · exact .inl (inj x y h)
  · exact .inr ⟨lt, rt, hl, hr, a, b, hf, ha, hb, hne, hd⟩

/-! ## The types of the examples -/

/-- `Square`: `ProgressiveContainer(active_fields=[1, 0, 1])` of a `uint16` and a `uint8`. -/
def squareDesc : Desc :=
  .progressiveContainer [true, false, true] ["side", "color"] [.uint 2, .uint 1]
/-- `One`: `ProgressiveContainer(active_fields=[1])` of a `uint64`. -/
def oneDesc : Desc := .progressiveContainer [true] ["a"] [.uint 8]
/-- `Two`: `ProgressiveContainer(active_fields=[1, 1])` of two `uint64`. -/
def twoDesc : Desc := .progressiveContainer [true, true] ["a", "b"] [.uint 8, .uint 8]
/-- `Pair`: `CompatibleUnion({1: One, 2: Two})`. -/
def pairDesc : Desc := .compatibleUnion [1, 2] [oneDesc, twoDesc]
/-- `MaybeU16`: `Union[None, uint16]`, with `hash=Hasher.shake256_320`. -/
def maybeDesc : Eip8526.TaggedDesc := .union .shake256_320 [none, some (.uint 2)]

/-! ## The types are legal -/

/-- Whether `wellFormed` accepts a type, as a `Bool` the kernel evaluates. -/
def wfOk (d : Desc) : Bool := match d.wellFormed with | .ok () => true | .error _ => false

theorem wf_of_wfOk {d : Desc} (h : wfOk d = true) : d.wellFormed = .ok () := by
  unfold wfOk at h; split at h <;> simp_all


theorem vecA_wf : (Desc.vector (.uint 8) 6).wellFormed = .ok () :=
  wf_of_wfOk (by decide +kernel)
theorem vecB_wf : (Desc.vector (.uint 16) 5).wellFormed = .ok () :=
  wf_of_wfOk (by decide +kernel)
theorem vecU256_wf : (Desc.vector (.uint 32) 3).wellFormed = .ok () :=
  wf_of_wfOk (by decide +kernel)
theorem bitvecC_wf : (Desc.bitVector 577).wellFormed = .ok () :=
  wf_of_wfOk (by decide +kernel)
theorem listD_wf : (Desc.list (.byteVector 80) 4).wellFormed = .ok () :=
  wf_of_wfOk (by decide +kernel)
theorem containerE_wf : (Desc.container ["x"] [.uint 8]).wellFormed = .ok () :=
  wf_of_wfOk (by decide +kernel)
theorem listF_wf : (Desc.list (.uint 8) 9).wellFormed = .ok () :=
  wf_of_wfOk (by decide +kernel)
theorem uint8_wf : (Desc.uint 8).wellFormed = .ok () :=
  wf_of_wfOk (by decide +kernel)
theorem byteList_wf : (Desc.byteList 100).wellFormed = .ok () :=
  wf_of_wfOk (by decide +kernel)
theorem bitList_wf : (Desc.bitList 600).wellFormed = .ok () :=
  wf_of_wfOk (by decide +kernel)
theorem plist_wf : (Desc.progressiveList (.uint 8) none).wellFormed = .ok () :=
  wf_of_wfOk (by decide +kernel)
theorem square_wf : squareDesc.wellFormed = .ok () :=
  wf_of_wfOk (by decide +kernel)
theorem one_wf : oneDesc.wellFormed = .ok () := wf_of_wfOk (by decide +kernel)
theorem two_wf : twoDesc.wellFormed = .ok () := wf_of_wfOk (by decide +kernel)

theorem one_two_compatible : isCompatible oneDesc twoDesc = true := by
  simp [isCompatible, oneDesc, twoDesc, Desc.nesting, Desc.deepestNesting, compatibleAt,
    layoutsAgree, placedOrdinals, layoutPairAgree, Desc.byteSequence, placedFields]

theorem pair_wf : pairDesc.wellFormed = .ok () := by
  simp only [pairDesc, Desc.wellFormed]
  have hrep : EthLib.Base.firstRepeated [1, 2] = none := by decide +kernel
  simp [Desc.allWellFormed, one_wf, two_wf, Desc.optionsCompatible, one_two_compatible,
    Bind.bind, Except.bind, hrep, minSelector, maxSelector]

/-! ## Roots from layouts -/

/-- The root of a layout from its leaves, as `hashTreeRoot8526At` computes it. -/
def layoutRoot40 (chunks : Array Bytes) (limit : Option Nat) (mixin : Option Bytes) :
    Except Err Bytes := do
  let root ← match limit with
    | none => pure (Eip8526.merkleizeProgressiveUnchecked40 chunks.toList)
    | some capacity => Eip8526.merkleizeBoundedUnchecked40 chunks (some capacity)
  match mixin with
  | none => return root
  | some word => return Eip8526.mixIn40 root word

theorem hashTreeRoot8526At_packed {b : Nat} {shape : Desc} {value : Value} {chunks : Array Bytes}
    {limit : Option Nat} {mixin : Option Bytes}
    (h : Eip8526.merkleLayout8526 shape value = .ok ⟨.packed chunks, limit, mixin⟩) :
    Eip8526.hashTreeRoot8526At (b + 1) shape value = layoutRoot40 chunks limit mixin := by
  rw [Eip8526.hashTreeRoot8526At]
  cases limit <;> cases mixin <;>
    simp [h, Bind.bind, Except.bind, Pure.pure, Except.pure, Eip8526.layoutChunksWith40,
      Leaves.count, layoutRoot40]

theorem hashTreeRoot8526At_nested {b : Nat} {shape : Desc} {value : Value}
    {values : List (Option (Desc × Value))} {limit : Option Nat} {mixin : Option Bytes}
    (h : Eip8526.merkleLayout8526 shape value = .ok ⟨.nested values, limit, mixin⟩) :
    Eip8526.hashTreeRoot8526At (b + 1) shape value = (do
      let chunks ← values.mapM fun slot => match slot with
        | none => pure Eip8526.zeroChunk40
        | some (s, v) => Eip8526.hashTreeRoot8526At b s v
      layoutRoot40 chunks.toArray limit mixin) := by
  rw [Eip8526.hashTreeRoot8526At]
  simp only [h, Bind.bind, Except.bind, Eip8526.layoutChunksWith40, Leaves.count,
    Option.getD_none, List.drop_zero, Nat.sub_zero, List.take_length, layoutRoot40]
  cases (values.mapM fun slot => match slot with
      | none => pure Eip8526.zeroChunk40
      | some (s, v) => Eip8526.hashTreeRoot8526At b s v) <;> rfl

private theorem bind_ok_eq {α β : Type} {x : Except Err α} {f : α → Except Err β} {a : α}
    (h : x = .ok a) : (x >>= f) = f a := by subst h; rfl

/-- Vector of basic values. -/
theorem htr_vector_basic {e : Desc} {n : Nat} {vs : List Value} {chunks : Array Bytes} {cap : Nat}
    (he : e.isBasic = true) (hnest : e.nesting = 1) (hn : vs.length = n)
    (hp : Eip8526.packBasic40 e vs = .ok chunks) (hc : Eip8526.chunksForBasic40 e n = .ok cap) :
    Eip8526.hashTreeRoot8526 (.vector e n) (.seq vs) =
      Eip8526.merkleizeBoundedUnchecked40 chunks (some cap) := by
  have hl : Eip8526.merkleLayout8526 (.vector e n) (.seq vs) =
      .ok ⟨.packed chunks, some cap, none⟩ := by
    simp [Eip8526.merkleLayout8526, Eip8526.sequenceLayout40, he, hn, hp, hc, Bind.bind,
      Except.bind, MerkleLayout.packing, Pure.pure, Except.pure]
  rw [Eip8526.hashTreeRoot8526, Desc.nesting, hnest, hashTreeRoot8526At_packed hl]
  simp [layoutRoot40, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases Eip8526.merkleizeBoundedUnchecked40 chunks (some cap) <;> rfl

/-- List of basic values. -/
theorem htr_list_basic {e : Desc} {limit : Nat} {vs : List Value} {chunks : Array Bytes}
    {cap : Nat} {word : Bytes}
    (he : e.isBasic = true) (hnest : e.nesting = 1) (hn : vs.length ≤ limit)
    (hp : Eip8526.packBasic40 e vs = .ok chunks) (hc : Eip8526.chunksForBasic40 e limit = .ok cap)
    (hw : Eip8526.lengthWord40 vs.length = .ok word) :
    Eip8526.hashTreeRoot8526 (.list e limit) (.seq vs) =
      (do let root ← Eip8526.merkleizeBoundedUnchecked40 chunks (some cap)
          return Eip8526.mixIn40 root word) := by
  have hl : Eip8526.merkleLayout8526 (.list e limit) (.seq vs) =
      .ok ⟨.packed chunks, some cap, some word⟩ := by
    have : ¬ limit < vs.length := by omega
    simp [Eip8526.merkleLayout8526, Eip8526.sequenceLayout40, he, this, hp, hc, hw, Bind.bind,
      Except.bind, MerkleLayout.packing, Pure.pure, Except.pure]
  rw [Eip8526.hashTreeRoot8526, Desc.nesting, hnest, hashTreeRoot8526At_packed hl]
  rfl

/-- Progressive list of basic values. -/
theorem htr_progressiveList_basic {e : Desc} {vs : List Value} {chunks : Array Bytes}
    {word : Bytes} (he : e.isBasic = true) (hnest : e.nesting = 1)
    (hp : Eip8526.packBasic40 e vs = .ok chunks)
    (hw : Eip8526.lengthWord40 vs.length = .ok word) :
    Eip8526.hashTreeRoot8526 (.progressiveList e none) (.seq vs) =
      .ok (Eip8526.mixIn40 (Eip8526.merkleizeProgressiveUnchecked40 chunks.toList) word) := by
  have hl : Eip8526.merkleLayout8526 (.progressiveList e none) (.seq vs) =
      .ok ⟨.packed chunks, none, some word⟩ := by
    simp [Eip8526.merkleLayout8526, Eip8526.sequenceLayout40, he, hp, hw, Bind.bind,
      Except.bind, MerkleLayout.packing, Pure.pure, Except.pure, boundCheck]
  rw [Eip8526.hashTreeRoot8526, Desc.nesting, hnest, hashTreeRoot8526At_packed hl]
  rfl

/-- Byte vector. -/
theorem htr_byteVector {n : Nat} {data : Bytes} (hn : data.size = n) :
    Eip8526.hashTreeRoot8526 (.byteVector n) (.bytes data) =
      Eip8526.merkleizeBoundedUnchecked40 (Eip8526.packBytes40 data)
        (some (Eip8526.chunksForBytes40 n)) := by
  have hl : Eip8526.merkleLayout8526 (.byteVector n) (.bytes data) =
      .ok ⟨.packed (Eip8526.packBytes40 data), some (Eip8526.chunksForBytes40 n), none⟩ := by
    simp [Eip8526.merkleLayout8526, hn, MerkleLayout.packing, Pure.pure, Except.pure]
  rw [Eip8526.hashTreeRoot8526, show (Desc.byteVector n).nesting = 0 + 1 from rfl,
    hashTreeRoot8526At_packed hl]
  simp [layoutRoot40, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases Eip8526.merkleizeBoundedUnchecked40 _ _ <;> rfl

/-- Byte list. -/
theorem htr_byteList {limit : Nat} {data : Bytes} {word : Bytes} (hn : data.size ≤ limit)
    (hw : Eip8526.lengthWord40 data.size = .ok word) :
    Eip8526.hashTreeRoot8526 (.byteList limit) (.bytes data) =
      (do let root ← Eip8526.merkleizeBoundedUnchecked40 (Eip8526.packBytes40 data)
            (some (Eip8526.chunksForBytes40 limit))
          return Eip8526.mixIn40 root word) := by
  have hl : Eip8526.merkleLayout8526 (.byteList limit) (.bytes data) =
      .ok ⟨.packed (Eip8526.packBytes40 data), some (Eip8526.chunksForBytes40 limit),
        some word⟩ := by
    have : ¬ limit < data.size := by omega
    simp [Eip8526.merkleLayout8526, this, hw, MerkleLayout.packing, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  rw [Eip8526.hashTreeRoot8526, show (Desc.byteList limit).nesting = 0 + 1 from rfl,
    hashTreeRoot8526At_packed hl]
  rfl

/-- Bitvector. -/
theorem htr_bitVector {n : Nat} {data : Array Bool} (hn : data.size = n) :
    Eip8526.hashTreeRoot8526 (.bitVector n) (.bits data) =
      Eip8526.merkleizeBoundedUnchecked40 (Eip8526.packBits40 data)
        (some (Eip8526.chunksForBits40 n)) := by
  have hl : Eip8526.merkleLayout8526 (.bitVector n) (.bits data) =
      .ok ⟨.packed (Eip8526.packBits40 data), some (Eip8526.chunksForBits40 n), none⟩ := by
    simp [Eip8526.merkleLayout8526, hn, MerkleLayout.packing, Pure.pure, Except.pure]
  rw [Eip8526.hashTreeRoot8526, show (Desc.bitVector n).nesting = 0 + 1 from rfl,
    hashTreeRoot8526At_packed hl]
  simp [layoutRoot40, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases Eip8526.merkleizeBoundedUnchecked40 _ _ <;> rfl

/-- Bitlist. -/
theorem htr_bitList {limit : Nat} {data : Array Bool} {word : Bytes} (hn : data.size ≤ limit)
    (hw : Eip8526.lengthWord40 data.size = .ok word) :
    Eip8526.hashTreeRoot8526 (.bitList limit) (.bits data) =
      (do let root ← Eip8526.merkleizeBoundedUnchecked40 (Eip8526.packBits40 data)
            (some (Eip8526.chunksForBits40 limit))
          return Eip8526.mixIn40 root word) := by
  have hl : Eip8526.merkleLayout8526 (.bitList limit) (.bits data) =
      .ok ⟨.packed (Eip8526.packBits40 data), some (Eip8526.chunksForBits40 limit),
        some word⟩ := by
    have : ¬ limit < data.size := by omega
    simp [Eip8526.merkleLayout8526, this, hw, MerkleLayout.packing, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  rw [Eip8526.hashTreeRoot8526, show (Desc.bitList limit).nesting = 0 + 1 from rfl,
    hashTreeRoot8526At_packed hl]
  rfl

private theorem mapM_some {α : Type} (f : α → Value) (sh : Desc)
    (g : Desc → Value → Except Err Bytes) (l : List α) :
    (l.map fun a => some (sh, f a)).mapM (fun slot => match slot with
        | none => pure Eip8526.zeroChunk40
        | some (s, v) => g s v) = l.mapM (fun a => g sh (f a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.mapM_cons, ih]

/-- `List[ByteVector[80], 4]`: the roots of the items, a tree of 4 leaves, the length. -/
theorem htr_listD {items : List Bytes} {roots : List Bytes} {word : Bytes}
    (hn : items.length ≤ 4)
    (hr : items.mapM (fun b => Eip8526.hashTreeRoot8526 (.byteVector 80) (.bytes b)) = .ok roots)
    (hw : Eip8526.lengthWord40 items.length = .ok word) :
    Eip8526.hashTreeRoot8526 (.list (.byteVector 80) 4) (.seq (items.map .bytes)) =
      (do let root ← Eip8526.merkleizeBoundedUnchecked40 roots.toArray (some 4)
          return Eip8526.mixIn40 root word) := by
  have hl : Eip8526.merkleLayout8526 (.list (.byteVector 80) 4) (.seq (items.map .bytes)) =
      .ok ⟨.nested (items.map fun b => some (.byteVector 80, .bytes b)), some 4, some word⟩ := by
    have : ¬ 4 < items.length := by omega
    simp [Eip8526.merkleLayout8526, Eip8526.sequenceLayout40, Desc.isBasic, this, hw,
      MerkleLayout.nesting, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [Eip8526.hashTreeRoot8526, show (Desc.list (.byteVector 80) 4).nesting = 1 + 1 from rfl,
    hashTreeRoot8526At_nested hl, mapM_some]
  rw [bind_ok_eq (show items.mapM (fun b => Eip8526.hashTreeRoot8526At 1 (.byteVector 80)
      (.bytes b)) = .ok roots from hr)]
  rfl

/-- `Container(x: uint64)`: one field, a tree of one leaf. -/
theorem htr_containerE {v : Value} {r : Bytes}
    (hr : Eip8526.hashTreeRoot8526 (.uint 8) v = .ok r) :
    Eip8526.hashTreeRoot8526 (.container ["x"] [.uint 8]) (.seq [v]) =
      Eip8526.merkleizeBoundedUnchecked40 #[r] (some 1) := by
  have hl : Eip8526.merkleLayout8526 (.container ["x"] [.uint 8]) (.seq [v]) =
      .ok ⟨.nested [some (.uint 8, v)], some 1, none⟩ := by
    simp [Eip8526.merkleLayout8526, MerkleLayout.nesting, Pure.pure, Except.pure]
  rw [Eip8526.hashTreeRoot8526, show (Desc.container ["x"] [.uint 8]).nesting = 1 + 1 from rfl,
    hashTreeRoot8526At_nested hl]
  have h1 : Eip8526.hashTreeRoot8526At 1 (.uint 8) v = .ok r := hr
  simp [List.mapM_cons, h1, Bind.bind, Except.bind, layoutRoot40, Pure.pure, Except.pure]
  cases Eip8526.merkleizeBoundedUnchecked40 #[r] (some 1) <;> rfl


/-- `Square`: the progressive tree of the side, a zero node and the color, then `active_fields`. -/
theorem htr_square {vs vc : Value} {rs rc w : Bytes}
    (hs : Eip8526.hashTreeRoot8526 (.uint 2) vs = .ok rs)
    (hc : Eip8526.hashTreeRoot8526 (.uint 1) vc = .ok rc)
    (hw : Eip8526.activeFieldsWord40 [true, false, true] = .ok w) :
    Eip8526.hashTreeRoot8526 squareDesc (.seq [vs, vc]) =
      .ok (Eip8526.mixIn40 (Eip8526.merkleizeProgressiveUnchecked40 [rs, Eip8526.zeroChunk40, rc]) w) := by
  have hl : Eip8526.merkleLayout8526 squareDesc (.seq [vs, vc]) =
      .ok ⟨.nested [some (.uint 2, vs), none, some (.uint 1, vc)], none, some w⟩ := by
    simp [squareDesc, Eip8526.merkleLayout8526, layoutSlots, placeSlots, hw, MerkleLayout.nesting,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [Eip8526.hashTreeRoot8526, show squareDesc.nesting = 1 + 1 from rfl,
    hashTreeRoot8526At_nested hl]
  have h1 : Eip8526.hashTreeRoot8526At 1 (.uint 2) vs = .ok rs := hs
  have h2 : Eip8526.hashTreeRoot8526At 1 (.uint 1) vc = .ok rc := hc
  simp [List.mapM_cons, h1, h2, Bind.bind, Except.bind, layoutRoot40, Pure.pure, Except.pure]

/-- `One`. -/
theorem htr_one {va : Value} {ra w : Bytes}
    (ha : Eip8526.hashTreeRoot8526 (.uint 8) va = .ok ra)
    (hw : Eip8526.activeFieldsWord40 [true] = .ok w) :
    Eip8526.hashTreeRoot8526 oneDesc (.seq [va]) =
      .ok (Eip8526.mixIn40 (Eip8526.merkleizeProgressiveUnchecked40 [ra]) w) := by
  have hl : Eip8526.merkleLayout8526 oneDesc (.seq [va]) =
      .ok ⟨.nested [some (.uint 8, va)], none, some w⟩ := by
    simp [oneDesc, Eip8526.merkleLayout8526, layoutSlots, placeSlots, hw, MerkleLayout.nesting,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [Eip8526.hashTreeRoot8526, show oneDesc.nesting = 1 + 1 from rfl,
    hashTreeRoot8526At_nested hl]
  have h1 : Eip8526.hashTreeRoot8526At 1 (.uint 8) va = .ok ra := ha
  simp [List.mapM_cons, h1, Bind.bind, Except.bind, layoutRoot40, Pure.pure, Except.pure]

/-- `Two`. -/
theorem htr_two {va vb : Value} {ra rb w : Bytes}
    (ha : Eip8526.hashTreeRoot8526 (.uint 8) va = .ok ra)
    (hb : Eip8526.hashTreeRoot8526 (.uint 8) vb = .ok rb)
    (hw : Eip8526.activeFieldsWord40 [true, true] = .ok w) :
    Eip8526.hashTreeRoot8526 twoDesc (.seq [va, vb]) =
      .ok (Eip8526.mixIn40 (Eip8526.merkleizeProgressiveUnchecked40 [ra, rb]) w) := by
  have hl : Eip8526.merkleLayout8526 twoDesc (.seq [va, vb]) =
      .ok ⟨.nested [some (.uint 8, va), some (.uint 8, vb)], none, some w⟩ := by
    simp [twoDesc, Eip8526.merkleLayout8526, layoutSlots, placeSlots, hw, MerkleLayout.nesting,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [Eip8526.hashTreeRoot8526, show twoDesc.nesting = 1 + 1 from rfl,
    hashTreeRoot8526At_nested hl]
  have h1 : Eip8526.hashTreeRoot8526At 1 (.uint 8) va = .ok ra := ha
  have h2 : Eip8526.hashTreeRoot8526At 1 (.uint 8) vb = .ok rb := hb
  simp [List.mapM_cons, h1, h2, Bind.bind, Except.bind, layoutRoot40, Pure.pure, Except.pure]

/-- `Pair`: the root of the chosen option, a tree of one leaf, then the selector. -/
theorem htr_pair {sel : Nat} {option : Desc} {data : Value} {r w : Bytes}
    (hopt : lookupOption [1, 2] [oneDesc, twoDesc] sel = .ok option)
    (hnest : option.nesting = 2)
    (hr : Eip8526.hashTreeRoot8526 option data = .ok r)
    (hw : Eip8526.selectorWord40 sel = .ok w) :
    Eip8526.hashTreeRoot8526 pairDesc (.union sel data) =
      (do let root ← Eip8526.merkleizeBoundedUnchecked40 #[r] (some 1)
          return Eip8526.mixIn40 root w) := by
  have hl : Eip8526.merkleLayout8526 pairDesc (.union sel data) =
      .ok ⟨.nested [some (option, data)], some 1, some w⟩ := by
    simp [pairDesc, Eip8526.merkleLayout8526, hopt, hw, MerkleLayout.nesting,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [Eip8526.hashTreeRoot8526, show pairDesc.nesting = 2 + 1 from rfl,
    hashTreeRoot8526At_nested hl]
  have h1 : Eip8526.hashTreeRoot8526At 2 option data = .ok r := by
    rw [← hnest]; exact hr
  simp [List.mapM_cons, h1, Bind.bind, Except.bind, layoutRoot40, Pure.pure, Except.pure]

theorem maybe_wf : maybeDesc.wellFormedWithHash = .ok () := by
  simp [maybeDesc, Eip8526.TaggedDesc.wellFormedWithHash, Eip8526.TaggedDesc.homogeneous,
    Eip8526.TaggedDesc.hash?, Eip8526.TaggedDesc.allHashesMatch, Bind.bind, Except.bind,
    Pure.pure, Except.pure]
  have hc : (match Eip8526.checkOrdinaryUnionOptions [none, some (Eip8526.TaggedDesc.uint 2)] with
      | .ok () => true | .error _ => false) = true := by decide +kernel
  have hu : (match (Desc.uint 2).wellFormed with | .ok () => true | .error _ => false) = true := by
    decide +kernel
  split at hc <;> split at hu <;> simp_all

/-- `MaybeU16`, selector 0: the zero node with the union selector 0. -/
theorem htr_maybe_none :
    Eip8526.hashTreeRootWithHash maybeDesc (.union 0 (.seq [])) =
      (do let w ← Eip8526.lengthWord40 0
          return Eip8526.mixIn40 Eip8526.zeroChunk40 w) := by
  have hw := maybe_wf
  simp only [maybeDesc] at hw
  simp [maybeDesc, Eip8526.hashTreeRootWithHash, Eip8526.TaggedDesc.resolveHash, hw,
    Eip8526.TaggedDesc.hash?, Eip8526.TaggedDesc.nesting, Eip8526.hashTreeRootTaggedAt,
    Eip8526.TaggedDesc.erase?, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- `MaybeU16`, selector 1: the root of the `uint16` with the union selector 1. -/
theorem htr_maybe_some {v : Value} {r : Bytes}
    (hr : Eip8526.hashTreeRoot8526 (.uint 2) v = .ok r) :
    Eip8526.hashTreeRootWithHash maybeDesc (.union 1 v) =
      (do let w ← Eip8526.lengthWord40 1
          return Eip8526.mixIn40 r w) := by
  have hw := maybe_wf
  simp only [maybeDesc] at hw
  simp [maybeDesc, Eip8526.hashTreeRootWithHash, Eip8526.TaggedDesc.resolveHash, hw,
    Eip8526.TaggedDesc.hash?, Eip8526.TaggedDesc.nesting, Eip8526.hashTreeRootTaggedAt,
    Eip8526.TaggedDesc.erase?, Bind.bind, Except.bind, Pure.pure, Except.pure, hr, maxSelector]

end Libssz.Eip8526
