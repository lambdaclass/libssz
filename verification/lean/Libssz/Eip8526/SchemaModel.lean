module
public import Libssz.Eip8526.Code.Types
@[expose] public section

/-!
# The model of `Schema40::validate`

`Schema40::validate` (`crates/ssz-merkle/src/merkle8526/schema.rs`) checks that a schema is a
legal SSZ type, all the way down, and that the options of every `CompatibleUnion` are
compatible with each other (EIP-8016). Its loops return early and break out of nested loops,
which Aeneas does not translate, so the Makefile keeps it opaque and
`scripts/complete_externals_8526.py` defines it as `validate` below.

This is a hand-written model, so it is trusted, not proven. It follows the Rust code check by
check and in the same order, so that it returns the same first error:

* `asSequence`, `progressiveLayoutOk`, `equivalent` and `compatible` are `as_sequence`,
  `progressive_layout_ok`, `equivalent` and `compatible`. `fields_match`,
  `progressive_compatible` and `all_options_compatible` are written inline. These functions
  return a `Bool` and have no effect, so the order in which they test the parts does not matter.
* `validateAt` is `Schema40::validate` with `validate_fields`, `validate_union` and
  `validate_compatible_union`. There the order matters: the first failed check gives the error.

`difftest-8526` runs `validate` against the Rust function on the schemas of the examples and on
generated legal and illegal schemas.

The indexed `while` loops are list functions. The Rust functions recurse into the parts of a
schema; here each function takes a fuel argument, which every recursive call decreases, so that
Lean accepts the definitions by structural recursion and the kernel can evaluate them. `validate`
starts with `2 ^ 64`. In a finite, acyclic schema no path goes through the same part twice, so its
depth is at most the number of parts in memory, below `2 ^ 64`, and the fuel never runs out.

**The model only speaks about finite, acyclic schemas.** The Lean `Schema40` is an inductive type,
so each of its values is a finite tree. That covers every schema that `#[derive(HashTreeRoot40)]`
and the `Shake<T>` wrappers build from the basic types: they are associated constants, and rustc
refuses a constant that depends on itself. The Rust `Schema40` holds `'static` references, which
handwritten code can make cyclic (`static S: Schema40 = Schema40::ProgressiveList(&S)`). Such a
schema has no counterpart in Lean, and the model says nothing about `Schema40::validate` on it.
-/

open Aeneas Aeneas.Std
open libssz_eip8526 libssz_eip8526.merkle8526 libssz_eip8526.merkle8526.schema

namespace Libssz.Eip8526.SchemaModel

/-- `as_sequence`: a vector or a list as its element, its length or limit, and whether it is a
list; a byte vector or a byte list as one of `uint8`. -/
def asSequence : Schema40 → Option (Schema40 × Nat × Bool)
  | .ByteVector n => some (.Uint 1#usize, n.val, false)
  | .ByteList n => some (.Uint 1#usize, n.val, true)
  | .Vector e n => some (e, n.val, false)
  | .List e n => some (e, n.val, true)
  | _ => none

/-- Whether `active_fields_word_40` refuses `active`: empty, longer than 256, or ending with
`false`. -/
def activeFieldsBad (active : List Bool) : Bool :=
  active.isEmpty || decide (256 < active.length) || active.getLast? != some true

/-- `progressive_layout_ok`: a legal `active_fields` with one `true` entry per field. -/
def progressiveLayoutOk (active : List Bool) (fieldCount : Nat) : Bool :=
  !activeFieldsBad active && active.count true == fieldCount

/-- The active positions of a progressive container, each with the field at it, in order. -/
def activeSlots (active : List Bool) (fields : List (Str × Schema40)) :
    List (Nat × Str × Schema40) :=
  ((List.range active.length).filter fun p => active.getD p false).zip fields

/-- Whether `f a b` holds for every pair `a`, `b` of `xs` with `a` before `b`. -/
def allPairs {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => true
  | a :: rest => rest.all (f a) && allPairs f rest

/-- Whether `f a b` holds for every pair `a`, `b` of `xs` with `a` before `b` or `a = b`. -/
def allPairsRefl {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => true
  | a :: rest => f a a && rest.all (f a) && allPairsRefl f rest

/-- `equivalent`: the same type, a byte vector or byte list being the vector or list of
`uint8`. With `fields_match(_, _, true)` inline. -/
def equivalent : Nat → Schema40 → Schema40 → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    match asSequence a, asSequence b with
    | some (ea, na, la), some (eb, nb, lb) => la == lb && na == nb && equivalent fuel ea eb
    | _, _ =>
      match a, b with
      | .Bool, .Bool => true
      | .Uint x, .Uint y => x == y
      | .Bitvector x, .Bitvector y => x == y
      | .Bitlist x, .Bitlist y => x == y
      | .ProgressiveBitlist, .ProgressiveBitlist => true
      | .ProgressiveList x, .ProgressiveList y => equivalent fuel x y
      | .Container x, .Container y =>
        x.val.length == y.val.length &&
          (x.val.zip y.val).all fun (p, q) => p.1 == q.1 && equivalent fuel p.2 q.2
      | .ProgressiveContainer afa fa, .ProgressiveContainer afb fb =>
        afa.val == afb.val && fa.val.length == fb.val.length &&
          (fa.val.zip fb.val).all fun (p, q) => p.1 == q.1 && equivalent fuel p.2 q.2
      | .Union x, .Union y =>
        x.val.length == y.val.length &&
          (x.val.zip y.val).all fun
            | (none, none) => true
            | (some p, some q) => equivalent fuel p q
            | _ => false
      | .CompatibleUnion x, .CompatibleUnion y =>
        -- The same selectors, each with the same type: the first option of `y` with the
        -- selector of each option of `x`.
        x.val.length == y.val.length &&
          x.val.all fun (s, t) =>
            match y.val.find? (fun o => o.1 == s) with
            | some (_, t') => equivalent fuel t t'
            | none => false
      | _, _ => false

/-- `compatible` (EIP-8016), `Schema40::is_compatible_with`. With `fields_match(_, _, false)`,
`progressive_compatible` and `all_options_compatible` inline. -/
def compatible : Nat → Schema40 → Schema40 → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    match asSequence a, asSequence b with
    | some (ea, na, la), some (eb, nb, lb) => la == lb && na == nb && compatible fuel ea eb
    | _, _ =>
      match a, b with
      | .Bool, .Bool => true
      | .Uint x, .Uint y => x == y
      | .Bitvector x, .Bitvector y => x == y
      | .Bitlist x, .Bitlist y => x == y
      | .ProgressiveBitlist, .ProgressiveBitlist => true
      | .ProgressiveList x, .ProgressiveList y => compatible fuel x y
      | .Container x, .Container y =>
        x.val.length == y.val.length &&
          (x.val.zip y.val).all fun (p, q) => p.1 == q.1 && compatible fuel p.2 q.2
      | .ProgressiveContainer afa fa, .ProgressiveContainer afb fb =>
        -- Every position active in both holds fields with the same name and compatible types,
        -- and no other field name is in both.
        progressiveLayoutOk afa.val fa.val.length && progressiveLayoutOk afb.val fb.val.length &&
          (activeSlots afa.val fa.val).all fun (pa, na, ta) =>
            (activeSlots afb.val fb.val).all fun (pb, nb, tb) =>
              if pa == pb then na == nb && compatible fuel ta tb else na != nb
      -- EIP-8016 gives ordinary unions no rule of their own: compatible only with themselves.
      | .Union _, .Union _ => equivalent fuel a b
      | .CompatibleUnion x, .CompatibleUnion y =>
        !x.val.isEmpty && !y.val.isEmpty &&
          allPairs (compatible fuel) (x.val.map Prod.snd ++ y.val.map Prod.snd)
      | _, _ => false

/-- The first error of a list of checks, in order, or `Ok`. -/
def firstErr : List (core.result.Result Unit Merkle40Error) →
    core.result.Result Unit Merkle40Error
  | [] => .Ok ()
  | .Ok () :: rest => firstErr rest
  | .Err e :: _ => .Err e

/-- Whether a name appears twice. -/
def hasDuplicate : List Str → Bool
  | [] => false
  | a :: rest => rest.contains a || hasDuplicate rest

/-- The selector checks of `validate_compatible_union`, option by option: a selector outside
`1..=127` is `InvalidSelector`, one already seen is `InvalidDeclaration`. -/
def selectorsOk : List Nat → List (Std.U8 × Schema40) → core.result.Result Unit Merkle40Error
  | _, [] => .Ok ()
  | seen, (sel, _) :: rest =>
    if sel.val == 0 || 127 < sel.val then .Err .InvalidSelector
    else if seen.contains sel.val then .Err .InvalidDeclaration
    else selectorsOk (seen ++ [sel.val]) rest

/-- `Schema40::validate`, with `validate_fields`, `validate_union` and
`validate_compatible_union` inline. -/
def validateAt : Nat → Schema40 → core.result.Result Unit Merkle40Error
  | 0, _ => .Err .InvalidDeclaration
  | fuel + 1, s =>
    match s with
    | .Bool | .ByteList _ | .Bitlist _ | .ProgressiveBitlist => .Ok ()
    | .Uint n => if n.val ∈ [1, 2, 4, 8, 16, 32] then .Ok () else .Err .InvalidDeclaration
    | .ByteVector n | .Bitvector n => if n.val == 0 then .Err .InvalidDeclaration else .Ok ()
    | .Vector e n => if n.val == 0 then .Err .InvalidDeclaration else validateAt fuel e
    | .List e _ | .ProgressiveList e => validateAt fuel e
    | .Container fields =>
      if fields.val.isEmpty then .Err .InvalidDeclaration
      -- `validate_fields`: no name twice, then each type.
      else if hasDuplicate (fields.val.map Prod.fst) then .Err .InvalidDeclaration
      else firstErr (fields.val.map fun f => validateAt fuel f.2)
    | .ProgressiveContainer active fields =>
      if !progressiveLayoutOk active.val fields.val.length then .Err .InvalidDeclaration
      else if hasDuplicate (fields.val.map Prod.fst) then .Err .InvalidDeclaration
      else firstErr (fields.val.map fun f => validateAt fuel f.2)
    | .Union options =>
      -- `validate_union`: 1 to 128 options, `None` only first and not alone, then each type.
      if options.val.isEmpty || 128 < options.val.length then .Err .InvalidDeclaration
      else if options.val.length == 1 && options.val.head?.any Option.isNone then
        .Err .InvalidDeclaration
      else if options.val.tail.any Option.isNone then .Err .InvalidDeclaration
      else firstErr (options.val.map fun
        | some t => validateAt fuel t
        | none => .Ok ())
    | .CompatibleUnion options =>
      -- `validate_compatible_union`: at least one option, the selectors, each type, then
      -- every option compatible with every other and with itself.
      if options.val.isEmpty then .Err .InvalidDeclaration
      else match selectorsOk [] options.val with
        | .Err e => .Err e
        | .Ok () =>
          match firstErr (options.val.map fun o => validateAt fuel o.2) with
          | .Err e => .Err e
          | .Ok () =>
            if allPairsRefl (compatible fuel) (options.val.map Prod.snd) then .Ok ()
            else .Err .IncompatibleOptions

/-- **The model of `Schema40::validate`.** -/
def validate (s : Schema40) : core.result.Result Unit Merkle40Error :=
  validateAt (2 ^ 64) s

end Libssz.Eip8526.SchemaModel
