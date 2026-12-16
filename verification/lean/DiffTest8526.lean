module
import Libssz.Eip8526.Code.Funs
import EthLib.Serialization.Ssz.Eip8526

/-!
# Differential test of the EIP-8526 SHAKE256/320 code: the Aeneas model and EthLib

Runs the Aeneas model of the EIP-8526 code of `ssz-merkle` (`Libssz/Eip8526/Code/`, through
`FunsExternal.lean`, so the models of `try_reserve_exact` and `Schema40::validate` are exercised
too) and EthLib's `EthLib.Serialization.Ssz.Eip8526` on the inputs the Rust test
(`../difftest-8526`) sends, which compares each answer with what the compiled Rust code gives.

Reads one operation per line from stdin and answers one line for each. Most answers are the
model's result, a tab, and EthLib's:

* `pair L R`; `zero K`: row `K` of `ZERO_HASHES_40` and `zeroSubtree40 K`;
* `merkleize LIMIT CHUNKS`, `inplace LIMIT CHUNKS`, `progressive CHUNKS`;
* `packbytes DATA`, `packbits NUMBITS DATA`, `packu64 VALUES`, `packu128 VALUES`,
  `packu256 VALUES`;
* `mixlen ROOT N`, `mixsel ROOT S`, `mixunion ROOT S`, `mixactive ROOT BITS`;
* `calc LEAF INDEX PROOF`, `verify LEAF INDEX ROOT PROOF`, `depth INDEX`;
* `branch INDEX`: the indices of a branch, comma-separated;
* the roots of the examples of `verif_example_8526.rs`: `rootA`, `rootB`, `rootC`, `rootD`,
  `rootE`, `rootF`, `rootG`, `rootU256`, `rootBL`, `rootBits`, `rootPL`, `rootSquare`,
  `rootOne`, `rootTwo`, `rootPair`, `rootMaybe`, against `hashTreeRoot8526` (and
  `hashTreeRootWithHash` for the ordinary union);
* `validate SCHEMA`: the model of `Schema40::validate` only; `compat SCHEMA SCHEMA`: the model of
  `Schema40::is_compatible_with`.

A node is 40 bytes in hex; a list of nodes or bytes is their concatenation, or `-` when empty.
`LIMIT` is a number or `-`. `VALUES` are comma-separated decimals (hex little-endian bytes for
`uint256`), or `-`. `BITS` is a string of `0` and `1`, or `-`. A model result is the value or
`E:` and the name of the `Merkle40Error`; an EthLib result is the value or `E`, and for
`mixactive` and `branch`, where Rust and EthLib differ on some inputs, `E:` and the reason of the
error (`Err.reason`).

A schema is a prefix list of tokens: `B`, `U n`, `BV n`, `BL n`, `V n` (bitvector), `L n`
(bitlist), `PB`, `VEC n S`, `LIST n S`, `PL S`, `C k (name S)…`, `PC m bit… k (name S)…`,
`UN k (N | S)…`, `CU k (selector S)…`.
-/

open Aeneas Aeneas.Std Result
open libssz_eip8526
open EthLib.Serialization.Ssz

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n]!

def toHex (l : List Nat) : String :=
  String.join (l.map fun b => String.ofList [hexDigit (b / 16), hexDigit (b % 16)])

def parseHex (s : String) : Option (List Nat) :=
  let digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  let rec go : List Char → Option (List Nat)
    | [] => some []
    | a :: b :: rest => do
      let x ← digit a; let y ← digit b; let r ← go rest; some ((16 * x + y) :: r)
    | [_] => none
  go s.toList

abbrev Node := Array Std.U8 40#usize

def u8 (n : Nat) : Std.U8 := ⟨BitVec.ofNat 8 n⟩
def u16 (n : Nat) : Std.U16 := ⟨BitVec.ofNat 16 n⟩
def u64 (n : Nat) : Std.U64 := ⟨BitVec.ofNat 64 n⟩
def u128 (n : Nat) : Std.U128 := ⟨BitVec.ofNat 128 n⟩
def usize (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩

def toArr (n : Std.Usize) (b : List Nat) : Option (Array Std.U8 n) :=
  let l : List Std.U8 := b.map u8
  if h : l.length = n.val then some (Array.from l h) else none

def toSlice {α : Type} (l : List α) : Option (Slice α) :=
  if h : l.length ≤ Usize.max then some (Slice.from l h) else none

partial def chunksOf (k : Nat) (b : List Nat) : List (List Nat) :=
  if b.isEmpty then [] else b.take k :: chunksOf k (b.drop k)

def parseBytes (s : String) : Option (List Nat) := if s = "-" then some [] else parseHex s

def parseNode (s : String) : Option Node := do toArr 40#usize (← parseHex s)

def parseNodes (s : String) : Option (List Node) := do
  (chunksOf 40 (← parseBytes s)).mapM (toArr 40#usize)

def parseNats (s : String) : Option (List Nat) :=
  if s = "-" then some [] else (s.splitOn ",").mapM String.toNat?

def parseLimit (s : String) : Option (Option Nat) :=
  if s = "-" then some none else (s.toNat?).map some

def parseBits (s : String) : Option (List Bool) :=
  if s = "-" then some [] else s.toList.mapM fun
    | '0' => some false
    | '1' => some true
    | _ => none

/-- Bits `0` to `n - 1` of `data`, little-endian in each byte. -/
def bitsOf (data : List Nat) (n : Nat) : Array Bool :=
  Array.ofFn (n := n) fun i => (data.getD (i.val / 8) 0) / 2 ^ (i.val % 8) % 2 == 1

def leNat (b : List Nat) : Nat := b.foldr (fun x acc => x + 256 * acc) 0

def nodeHex (n : Node) : String := toHex (n.val.map (·.val))

def nodesHex (l : List Node) : String := if l.isEmpty then "-" else String.join (l.map nodeHex)

def bytesOfNode (n : Node) : Bytes := ⟨(n.val.map fun x => UInt8.ofNat x.val).toArray⟩

def bytesOfList (l : List Nat) : Bytes := ⟨(l.map UInt8.ofNat).toArray⟩

def specHex (b : Bytes) : String := toHex (b.data.toList.map (·.toNat))

def specChunks (a : Array Bytes) : String :=
  if a.isEmpty then "-" else String.join (a.toList.map specHex)

def errName : merkle8526.Merkle40Error → String
  | .ChunkCountExceedsLimit => "ChunkCountExceedsLimit"
  | .LengthExceedsLimit => "LengthExceedsLimit"
  | .InvalidSelector => "InvalidSelector"
  | .InvalidUnionSelector => "InvalidUnionSelector"
  | .InvalidActiveFields => "InvalidActiveFields"
  | .InvalidEncoding => "InvalidEncoding"
  | .AllocationFailed => "AllocationFailed"
  | .InvalidGeneralizedIndex => "InvalidGeneralizedIndex"
  | .ProofLengthMismatch => "ProofLengthMismatch"
  | .LeafCountMismatch => "LeafCountMismatch"
  | .EmptyIndices => "EmptyIndices"
  | .DuplicateIndex => "DuplicateIndex"
  | .RelatedIndices => "RelatedIndices"
  | .IncompleteProof => "IncompleteProof"
  | .IncompatibleOptions => "IncompatibleOptions"
  | .InvalidDeclaration => "InvalidDeclaration"
  | .InvalidPath => "InvalidPath"

/-- A computation of the model: its value, or `PANIC` or `DIV`. -/
def run {α : Type} (r : Result α) (f : α → String) : String :=
  match r.match with
  | .ok v => f v
  | .vis _ _ => "PANIC"
  | .div => "DIV"

/-- A Rust `Result` of the model. -/
def res {α : Type} (f : α → String) (r : core.result.Result α merkle8526.Merkle40Error) :
    String :=
  match r with
  | .Ok v => f v
  | .Err e => "E:" ++ errName e

/-- A result of EthLib. -/
def spec {α : Type} (r : Except Err α) (f : α → String) : String :=
  match r with
  | .ok v => f v
  | .error _ => "E"

/-- A result of EthLib, with the reason of an error. -/
def specReason {α : Type} (r : Except Err α) (f : α → String) : String :=
  match r with
  | .ok v => f v
  | .error e => "E:" ++ e.reason

def both (model spec : String) : String := model ++ "\t" ++ spec

def natsText (l : List Nat) : String :=
  if l.isEmpty then "-" else String.intercalate "," (l.map toString)

def uintSeq (vs : List Nat) : Value := .seq (vs.map .uint)

def oneDesc : Desc := .progressiveContainer [true] ["a"] [.uint 8]
def twoDesc : Desc := .progressiveContainer [true, true] ["a", "b"] [.uint 8, .uint 8]

def root8526 (d : Desc) (v : Value) : String := spec (Eip8526.hashTreeRoot8526 d v) specHex

/-! ### The derived roots of `verif_example_8526.rs` -/

section
open verif_example_8526
abbrev hashE := E.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
abbrev hashSquare := Square.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
abbrev hashOne := One.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
abbrev hashTwo := Two.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
abbrev hashPair := Pair.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
abbrev hashMaybe := MaybeU16.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40
end

/-! ### Schemas -/

def mkStr (s : String) : Option Str :=
  toSlice (s.toUTF8.toList.map fun b => u8 b.toNat)

section
open merkle8526.schema
mutual
partial def parseSchema : List String → Option (Schema40 × List String)
  | "B" :: r => some (.Bool, r)
  | "U" :: n :: r => do some (.Uint (usize (← n.toNat?)), r)
  | "BV" :: n :: r => do some (.ByteVector (usize (← n.toNat?)), r)
  | "BL" :: n :: r => do some (.ByteList (usize (← n.toNat?)), r)
  | "V" :: n :: r => do some (.Bitvector (usize (← n.toNat?)), r)
  | "L" :: n :: r => do some (.Bitlist (usize (← n.toNat?)), r)
  | "PB" :: r => some (.ProgressiveBitlist, r)
  | "VEC" :: n :: r => do
    let (e, r) ← parseSchema r
    some (.Vector e (usize (← n.toNat?)), r)
  | "LIST" :: n :: r => do
    let (e, r) ← parseSchema r
    some (.List e (usize (← n.toNat?)), r)
  | "PL" :: r => do
    let (e, r) ← parseSchema r
    some (.ProgressiveList e, r)
  | "C" :: k :: r => do
    let (fs, r) ← parseFields (← k.toNat?) r
    some (.Container (← toSlice fs), r)
  | "PC" :: m :: r => do
    let m ← m.toNat?
    let bits ← (r.take m).mapM fun
      | "1" => some true
      | "0" => some false
      | _ => none
    match r.drop m with
    | k :: r =>
      let (fs, r) ← parseFields (← k.toNat?) r
      some (.ProgressiveContainer (← toSlice bits) (← toSlice fs), r)
    | [] => none
  | "UN" :: k :: r => do
    let (os, r) ← parseOptions (← k.toNat?) r
    some (.Union (← toSlice os), r)
  | "CU" :: k :: r => do
    let (os, r) ← parseSelected (← k.toNat?) r
    some (.CompatibleUnion (← toSlice os), r)
  | _ => none

partial def parseFields : Nat → List String → Option (List (Str × Schema40) × List String)
  | 0, r => some ([], r)
  | k + 1, fieldName :: r => do
    let (s, r) ← parseSchema r
    let (rest, r) ← parseFields k r
    some ((← mkStr fieldName, s) :: rest, r)
  | _, [] => none

partial def parseOptions : Nat → List String → Option (List (Option Schema40) × List String)
  | 0, r => some ([], r)
  | k + 1, "N" :: r => do
    let (rest, r) ← parseOptions k r
    some (none :: rest, r)
  | k + 1, r => do
    let (s, r) ← parseSchema r
    let (rest, r) ← parseOptions k r
    some (some s :: rest, r)

partial def parseSelected : Nat → List String → Option (List (Std.U8 × Schema40) × List String)
  | 0, r => some ([], r)
  | k + 1, sel :: r => do
    let (s, r) ← parseSchema r
    let (rest, r) ← parseSelected k r
    some ((u8 (← sel.toNat?), s) :: rest, r)
  | _, [] => none
end
end

def showValidate : core.result.Result Unit merkle8526.Merkle40Error → String
  | .Ok () => "Ok"
  | .Err e => "E:" ++ errName e

/-! ### Operations -/

def answer (line : String) : Option String :=
  match line.splitOn " " with
  | ["pair", a, b] => do
    let a ← parseNode a
    let b ← parseNode b
    some (both (run (keccak40.shake256_pair_40 a b) nodeHex)
      (specHex (Eip8526.combine40 (bytesOfNode a) (bytesOfNode b))))
  | ["zero", k] => do
    let k ← k.toNat?
    some (both (run (Array.index_usize merkle8526.ZERO_HASHES_40 (usize k)) nodeHex)
      (specHex (Eip8526.zeroSubtree40 k)))
  | ["merkleize", lim, cs] => do
    let l ← parseLimit lim
    let nodes ← parseNodes cs
    some (both (run (merkle8526.merkleize_40 (← toSlice nodes) (l.map usize)) (res nodeHex))
      (spec (Eip8526.merkleizeBounded40 (nodes.map bytesOfNode).toArray l) specHex))
  | ["inplace", lim, cs] => do
    let l ← parseLimit lim
    let nodes ← parseNodes cs
    some (both (run (merkle8526.merkleize_in_place_40 (← toSlice nodes) (l.map usize))
        fun (r, _) => res nodeHex r)
      (spec (Eip8526.merkleizeBounded40 (nodes.map bytesOfNode).toArray l) specHex))
  | ["progressive", cs] => do
    let nodes ← parseNodes cs
    some (both (run (merkle8526.merkleize_progressive_40 (← toSlice nodes)) (res nodeHex))
      (spec (Eip8526.merkleizeProgressive40 (nodes.map bytesOfNode)) specHex))
  | ["packbytes", d] => do
    let data ← parseBytes d
    some (both (run (merkle8526.pack_bytes_40 (← toSlice (data.map u8)))
        (res fun v => nodesHex v.val))
      (specChunks (Eip8526.packBytes40 (bytesOfList data))))
  | ["packbits", n, d] => do
    let n ← n.toNat?
    let data ← parseBytes d
    some (both (run (merkle8526.pack_bits_40 (← toSlice (data.map u8)) (usize n))
        (res fun v => nodesHex v.val))
      (if 8 * data.length < n then "E" else specChunks (Eip8526.packBits40 (bitsOf data n))))
  | ["packu64", vs] => do
    let vs ← parseNats vs
    some (both (run (verif_example_8526.pack_u64 (← toSlice (vs.map u64)))
        (res fun v => nodesHex v.val))
      (spec (Eip8526.packBasic40 (.uint 8) (vs.map .uint)) specChunks))
  | ["packu128", vs] => do
    let vs ← parseNats vs
    some (both (run (verif_example_8526.pack_u128 (← toSlice (vs.map u128)))
        (res fun v => nodesHex v.val))
      (spec (Eip8526.packBasic40 (.uint 16) (vs.map .uint)) specChunks))
  | ["packu256", vs] => do
    let vs ← if vs = "-" then some [] else (vs.splitOn ",").mapM parseHex
    let arrs ← vs.mapM (toArr 32#usize)
    some (both (run (verif_example_8526.pack_u256 (← toSlice arrs))
        (res fun v => nodesHex v.val))
      (spec (Eip8526.packBasic40 (.uint 32) (vs.map fun b => .uint (leNat b))) specChunks))
  | ["mixlen", r, n] => do
    let root ← parseNode r
    let n ← n.toNat?
    some (both (run (merkle8526.mix_in_length_40 root (usize n)) nodeHex)
      (spec (Eip8526.mixInLength40 (bytesOfNode root) n) specHex))
  | ["mixsel", r, s] => do
    let root ← parseNode r
    let s ← s.toNat?
    some (both (run (merkle8526.mix_in_selector_40 root (u8 s)) (res nodeHex))
      (spec (Eip8526.mixInSelector40 (bytesOfNode root) s) specHex))
  | ["mixunion", r, s] => do
    let root ← parseNode r
    let s ← s.toNat?
    some (both (run (merkle8526.mix_in_union_selector_40 root (u8 s)) (res nodeHex))
      (spec (Eip8526.mixInUnionSelector40 (bytesOfNode root) s) specHex))
  | ["mixactive", r, bs] => do
    let root ← parseNode r
    let bits ← parseBits bs
    some (both (run (merkle8526.mix_in_active_fields_40 root (← toSlice bits)) (res nodeHex))
      (specReason (Eip8526.mixInActiveFields40 (bytesOfNode root) bits) specHex))
  | ["calc", l, i, p] => do
    let leaf ← parseNode l
    let index ← i.toNat?
    let proof ← parseNodes p
    some (both (run (merkle8526.proof.calculate_merkle_root_40 leaf (← toSlice proof) (u64 index))
        (res nodeHex))
      (spec (Eip8526.calculateMerkleRoot40 (bytesOfNode leaf) (proof.map bytesOfNode) index)
        specHex))
  | ["verify", l, i, r, p] => do
    let leaf ← parseNode l
    let index ← i.toNat?
    let root ← parseNode r
    let proof ← parseNodes p
    some (both (run (merkle8526.proof.verify_merkle_proof_40 leaf (← toSlice proof) (u64 index)
        root) (res toString))
      (spec (Eip8526.verifyMerkleProof40 (bytesOfNode leaf) (proof.map bytesOfNode) index
        (bytesOfNode root)) toString))
  | ["depth", i] => do
    let index ← i.toNat?
    some (both (run (merkle8526.gindex.gindex_depth_40 (u64 index)) (res fun d => toString d.val))
      (spec (Eip8526.gindexDepth40 index) toString))
  | ["branch", i] => do
    let index ← i.toNat?
    some (both (run (merkle8526.gindex.get_branch_indices (u64 index))
        (res fun v => natsText (v.val.map (·.val))))
      (specReason (getBranchIndices index) natsText))
  | ["rootA", vs] => do
    let vs ← parseNats vs
    let l := vs.map u64
    if h : l.length = (6#usize).val then
      some (both (run (verif_example_8526.vector_a_root (Array.from l h)) (res nodeHex))
        (root8526 (.vector (.uint 8) 6) (uintSeq vs)))
    else none
  | ["rootB", vs] => do
    let vs ← parseNats vs
    let l := vs.map u128
    if h : l.length = (5#usize).val then
      some (both (run (verif_example_8526.vector_b_root (Array.from l h)) (res nodeHex))
        (root8526 (.vector (.uint 16) 5) (uintSeq vs)))
    else none
  | ["rootC", d] => do
    let data ← parseHex d
    some (both (run (verif_example_8526.bitvector_c_root (← toArr 73#usize data)) (res nodeHex))
      (root8526 (.bitVector 577) (.bits (bitsOf data 577))))
  | ["rootD", d] => do
    let items := chunksOf 80 (← parseBytes d)
    let arrs ← items.mapM (toArr 80#usize)
    some (both (run (verif_example_8526.list_d_root (← toSlice arrs)) (res nodeHex))
      (root8526 (.list (.byteVector 80) 4) (.seq (items.map fun b => .bytes (bytesOfList b)))))
  | ["rootE", x] => do
    let x ← x.toNat?
    some (both (run (hashE ⟨u64 x⟩) (res nodeHex))
      (root8526 (.container ["x"] [.uint 8]) (uintSeq [x])))
  | ["rootF", vs] => do
    let vs ← parseNats vs
    some (both (run (verif_example_8526.list_f_root (← toSlice (vs.map u64))) (res nodeHex))
      (root8526 (.list (.uint 8) 9) (uintSeq vs)))
  | ["rootG", v] => do
    let v ← v.toNat?
    some (both (run (verif_example_8526.basic_g_root (u64 v)) (res nodeHex))
      (root8526 (.uint 8) (.uint v)))
  | ["rootU256", vs] => do
    let vs ← (vs.splitOn ",").mapM parseHex
    let arrs ← vs.mapM (toArr 32#usize)
    if h : arrs.length = (3#usize).val then
      some (both (run (verif_example_8526.vector_u256_root (Array.from arrs h)) (res nodeHex))
        (root8526 (.vector (.uint 32) 3) (uintSeq (vs.map leNat))))
    else none
  | ["rootBL", d] => do
    let data ← parseBytes d
    some (both (run (verif_example_8526.byte_list_root (← toSlice (data.map u8))) (res nodeHex))
      (root8526 (.byteList 100) (.bytes (bytesOfList data))))
  | ["rootBits", n, d] => do
    let n ← n.toNat?
    let data ← parseBytes d
    some (both (run (verif_example_8526.bitlist_root (← toSlice (data.map u8)) (usize n))
        (res nodeHex))
      (if 8 * data.length < n then "E" else root8526 (.bitList 600) (.bits (bitsOf data n))))
  | ["rootPL", vs] => do
    let vs ← parseNats vs
    some (both (run (verif_example_8526.progressive_list_root (← toSlice (vs.map u64)))
        (res nodeHex))
      (root8526 (.progressiveList (.uint 8) none) (uintSeq vs)))
  | ["rootSquare", s, c] => do
    let s ← s.toNat?
    let c ← c.toNat?
    some (both (run (hashSquare ⟨u16 s, u8 c⟩) (res nodeHex))
      (root8526 (.progressiveContainer [true, false, true] ["side", "color"] [.uint 2, .uint 1])
        (uintSeq [s, c])))
  | ["rootOne", a] => do
    let a ← a.toNat?
    some (both (run (hashOne ⟨u64 a⟩) (res nodeHex))
      (root8526 oneDesc (uintSeq [a])))
  | ["rootTwo", a, b] => do
    let a ← a.toNat?
    let b ← b.toNat?
    some (both (run (hashTwo ⟨u64 a, u64 b⟩) (res nodeHex))
      (root8526 twoDesc (uintSeq [a, b])))
  | ["rootPair", "1", a] => do
    let a ← a.toNat?
    some (both (run (hashPair (.One ⟨u64 a⟩)) (res nodeHex))
      (root8526 (.compatibleUnion [1, 2] [oneDesc, twoDesc]) (.union 1 (uintSeq [a]))))
  | ["rootPair", "2", a, b] => do
    let a ← a.toNat?
    let b ← b.toNat?
    some (both (run (hashPair (.Two ⟨u64 a, u64 b⟩)) (res nodeHex))
      (root8526 (.compatibleUnion [1, 2] [oneDesc, twoDesc]) (.union 2 (uintSeq [a, b]))))
  | ["rootMaybe", "0"] =>
    some (both (run (hashMaybe .None) (res nodeHex))
      (spec (Eip8526.hashTreeRootWithHash (.union .shake256_320 [none, some (.uint 2)])
        (.union 0 (.seq []))) specHex))
  | ["rootMaybe", "1", v] => do
    let v ← v.toNat?
    some (both (run (hashMaybe (.Some (u16 v))) (res nodeHex))
      (spec (Eip8526.hashTreeRootWithHash (.union .shake256_320 [none, some (.uint 2)])
        (.union 1 (.uint v))) specHex))
  | "validate" :: rest => do
    let (s, r) ← parseSchema (rest.filter (· ≠ ""))
    if r.isEmpty then some (showValidate (Libssz.Eip8526.SchemaModel.validate s)) else none
  | "compat" :: rest => do
    let (a, r) ← parseSchema (rest.filter (· ≠ ""))
    let (b, r) ← parseSchema r
    if r.isEmpty then some (toString (Libssz.Eip8526.SchemaModel.compatible (2 ^ 64) a b))
    else none
  | _ => none

public def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := String.ofList (line.toList.filter fun ch => ch ≠ '\n' ∧ ch ≠ '\r')
    stdout.putStrLn ((answer line).getD "BAD_INPUT")
  stdout.flush
