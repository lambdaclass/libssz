"""Completes TypesExternal.lean and FunsExternal.lean of the EIP-8526 SHAKE256/320 code of
libssz-merkle from the templates Aeneas generates.

Usage: python3 complete_externals_8526.py DIR
     (DIR has TypesExternal_Template.lean and FunsExternal_Template.lean; the script writes
     TypesExternal.lean and FunsExternal.lean and deletes the templates. It also rewrites the
     shape of the `ZERO_HASHES_40` table in Funs.lean: see below)

Aeneas leaves three declarations as `axiom`. Each one is replaced by a hand-written definition:

* `alloc::collections::TryReserveError`: `Unit`. The code only tests whether a reservation
  failed, never what the error says.
* `Vec::try_reserve_exact`: always succeeds and leaves the vector as it is, the same modeling
  assumption as `Vec::reserve` in the codec (allocating memory never fails). The real call
  fails past `isize::MAX` bytes or when memory runs out, and the code then returns
  `Merkle40Error::AllocationFailed`; the theorems are about runs where every reservation
  succeeds.
* `Schema40::validate`: the model in `Libssz/Eip8526/SchemaModel.lean`. Its loops return early
  and break out of nested loops, which Aeneas does not translate, so the Makefile keeps it
  opaque. The model is written from `crates/ssz-merkle/src/merkle8526/schema.rs`, check for
  check and in the same order, and `difftest-8526` runs it against the Rust function.

If a template has any other `axiom`, if Funs.lean or Types.lean has an `axiom` or a `sorry`,
or if an entry point of the proofs is missing from Funs.lean, the script fails: it has to be
inspected by hand.

**The `ZERO_HASHES_40` table.** Aeneas writes it as a single term, an array of 65 arrays of 40
literal bytes, which Lean cannot elaborate in reasonable memory (see
`complete_externals_merkle.py`). The script only changes its shape: each row becomes a separate
definition (`ZERO_HASHES_40.row0` … `ZERO_HASHES_40.row64`) and the table is the array of those
65 rows. The bytes are the same, in the same order. The proof recomputes the 64 hashes, so a
table with one byte changed would not pass. The `Source:` line of the table names the file
`build.rs` writes in Cargo's `OUT_DIR`, under a directory named after a build hash; the script
replaces that path with `OUT_DIR/zero_hashes_40.rs`, so that the model does not depend on the
checkout.
"""
import os
import re
import sys

MODEL = "Libssz.Eip8526.SchemaModel"

TRY_RESERVE = """@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::try_reserve_exact"]
axiom alloc.vec.Vec.try_reserve_exact
  {T : Type _} (A : Type _) :
  alloc.vec.Vec T → Std.Usize → Result ((core.result.Result Unit
    alloc.collections.TryReserveError) × (alloc.vec.Vec T))
"""

VALIDATE = """axiom merkle8526.schema.Schema40.validate
  :
  merkle8526.schema.Schema40 → Result (core.result.Result Unit
    merkle8526.Merkle40Error)
"""

FUNCTIONS = [
    ("try_reserve_exact", TRY_RESERVE,
     "/- Hand-written model: the reservation succeeds and the vector is unchanged (Aeneas'\n"
     "`Vec` has no capacity). Allocating memory never fails, as everywhere in the model. -/\n",
     "fun v _ => ok (core.result.Result.Ok (), v)"),
    ("validate", VALIDATE,
     f"/- Hand-written model: see `Libssz/Eip8526/SchemaModel.lean`. -/\n",
     f"fun s => ok ({MODEL}.validate s)"),
]

TRY_RESERVE_ERROR = """@[rust_type "alloc::collections::TryReserveError"]
axiom alloc.collections.TryReserveError : Type
"""

# The Aeneas names of the functions the proofs start from: the script fails if one is missing.
ENTRY_POINTS = [
    "keccak40.shake256_pair_40",
    "keccak40.keccak_f1600",
    "merkle8526.pack_bytes_40",
    "merkle8526.pack_bits_40",
    "merkle8526.pack_basic_40",
    "merkle8526.merkleize_40",
    "merkle8526.merkleize_in_place_40",
    "merkle8526.merkleize_progressive_40",
    "merkle8526.mix_in_length_40",
    "merkle8526.mix_in_selector_40",
    "merkle8526.mix_in_union_selector_40",
    "merkle8526.mix_in_active_fields_40",
    "merkle8526.proof.calculate_merkle_root_40",
    "merkle8526.proof.verify_merkle_proof_40",
    "merkle8526.gindex.gindex_depth_40",
    "merkle8526.gindex.get_branch_indices",
    "merkle8526.types.vector_root_40",
    "merkle8526.types.list_root_40",
    "merkle8526.types.progressive_list_root_40",
    "verif_example_8526.vector_a_root",
    "verif_example_8526.vector_b_root",
    "verif_example_8526.bitvector_c_root",
    "verif_example_8526.list_d_root",
    "verif_example_8526.list_f_root",
    "verif_example_8526.basic_g_root",
    "verif_example_8526.vector_u256_root",
    "verif_example_8526.byte_list_root",
    "verif_example_8526.bitlist_root",
    "verif_example_8526.progressive_list_root",
    "verif_example_8526.E.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40",
    "verif_example_8526.Square.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40"
    ".hash_tree_root_40",
    "verif_example_8526.Pair.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40.hash_tree_root_40",
    "verif_example_8526.MaybeU16.Insts.Libssz_merkleMerkle8526TypesHashTreeRoot40"
    ".hash_tree_root_40",
]


def complete_functions(src):
    src = src.replace(
        '-- This is a template file: rename it to "FunsExternal.lean" and fill the holes.',
        "-- Generated by scripts/complete_externals_8526.py from the Aeneas template.")
    imports = "public import Libssz.Eip8526.Code.Types\n"
    assert src.count(imports) == 1, "the header of the functions template changed"
    src = src.replace(imports, imports + f"public import {MODEL}\n")
    for name, signature, comment, body in FUNCTIONS:
        assert src.count(signature) == 1, f"the signature of {name} changed in the template"
        definition = signature.replace("axiom ", "def ", 1).rstrip("\n")
        src = src.replace(signature, comment + definition + " :=\n  " + body + "\n")
    assert "axiom" not in src, "an axiom was left without a model in FunsExternal"
    assert "sorry" not in src, "FunsExternal has a sorry"
    return src


def complete_types(src):
    src = src.replace(
        '-- This is a template file: rename it to "TypesExternal.lean" and fill the holes.',
        "-- Generated by scripts/complete_externals_8526.py from the Aeneas template.")
    assert src.count(TRY_RESERVE_ERROR) == 1, "the declaration of TryReserveError changed"
    src = src.replace(TRY_RESERVE_ERROR, """/- Hand-written model: the code only tests whether a reservation failed. -/
@[rust_type "alloc::collections::TryReserveError"]
abbrev alloc.collections.TryReserveError : Type := Unit
""")
    assert "axiom" not in src, "an axiom was left without a model in TypesExternal"
    assert "sorry" not in src, "TypesExternal has a sorry"
    return src


TABLE_START = (
    "@[global_simps, irreducible]\n"
    "def merkle8526.ZERO_HASHES_40 : Array (Array Std.U8 40#usize) 65#usize :=\n"
    "  let a := Array.repeat 40#usize 0#u8\n"
    "  Array.make 65#usize [\n"
    "    a,\n")
TABLE_END = "\n      ]\n    ]\n"
TABLE_SOURCE = re.compile(
    r"    Source: 'target/[^']*/build/libssz-merkle/[0-9a-f]+/out/zero_hashes_40\.rs'")


def split_table(src):
    assert src.count(TABLE_START) == 1, "the shape of ZERO_HASHES_40 changed in Funs.lean"
    i = src.index(TABLE_START)
    j = src.index(TABLE_END, i) + len(TABLE_END)
    body = src[i + len(TABLE_START):j - len("    ]\n")]
    rows = re.findall(r"Array\.make 40#usize \[([^\]]*)\]", body)
    assert len(rows) == 64, f"ZERO_HASHES_40: {len(rows)} literal rows, expected 64"
    rest = re.sub(r"Array\.make 40#usize \[[^\]]*\]", "", body)
    assert set(rest) <= set(" ,\n"), "ZERO_HASHES_40 has something besides the rows"
    bytes_ = [[int(b) for b in re.findall(r"(\d+)#u8", f)] for f in rows]
    assert all(len(f) == 40 and all(0 <= b < 256 for b in f) for f in bytes_)
    assert all(re.sub(r"\d+#u8|[\s,]", "", f) == "" for f in rows)
    defs = ["/-- Row 0 of `ZERO_HASHES_40`: the zero node. -/\n"
            "def merkle8526.ZERO_HASHES_40.row0 : Array Std.U8 40#usize :=\n"
            "  Array.repeat 40#usize 0#u8\n"]
    for k, f in enumerate(bytes_, start=1):
        lines = [", ".join(f"{b}#u8" for b in f[m:m + 8]) for m in range(0, 40, 8)]
        defs.append(f"/-- Row {k} of `ZERO_HASHES_40`. -/\n"
                    f"def merkle8526.ZERO_HASHES_40.row{k} : Array Std.U8 40#usize :=\n"
                    "  Array.make 40#usize [\n    " + ",\n    ".join(lines) + "\n  ]\n")
    table = ("@[global_simps, irreducible]\n"
             "def merkle8526.ZERO_HASHES_40 : Array (Array Std.U8 40#usize) 65#usize :=\n"
             "  Array.make 65#usize [\n    "
             + ",\n    ".join(f"merkle8526.ZERO_HASHES_40.row{k}" for k in range(65))
             + "\n  ]\n")
    # The rows go before the doc comment of the table.
    doc = src.rindex("/-- [libssz_merkle::merkle8526::ZERO_HASHES_40]", 0, i)
    header = src[doc:i]
    assert len(TABLE_SOURCE.findall(header)) == 1, "the Source of ZERO_HASHES_40 changed"
    header = TABLE_SOURCE.sub("    Source: 'OUT_DIR/zero_hashes_40.rs'", header)
    notice = ("-- The 65 rows of `ZERO_HASHES_40`, split by scripts/complete_externals_8526.py\n"
              "-- so that Lean can elaborate the table. The bytes are the ones Aeneas generated.\n")
    return src[:doc] + notice + "\n".join(defs) + "\n" + header + table + src[j:]


def check_funs(src):
    assert "sorry" not in src, "Funs.lean has a sorry"
    assert not re.search(r"^axiom ", src, re.M), "Funs.lean has an axiom"
    for name in ENTRY_POINTS:
        assert re.search(rf"^def\s+{re.escape(name)}\b", src, re.M), f"{name} is missing"


def write(path, text):
    """Writes `text` with exactly one newline at the end: the templates end with a blank line."""
    with open(path, "w") as f:
        f.write(text.rstrip("\n") + "\n")


def main():
    folder = sys.argv[1]
    types_template = os.path.join(folder, "TypesExternal_Template.lean")
    with open(types_template) as f:
        external_types = complete_types(f.read())
    write(os.path.join(folder, "TypesExternal.lean"), external_types)
    os.remove(types_template)
    with open(os.path.join(folder, "Types.lean")) as f:
        types = f.read()
    assert "sorry" not in types and not re.search(r"^axiom ", types, re.M), \
        "Types.lean has an axiom or a sorry"
    funs = os.path.join(folder, "Funs.lean")
    with open(funs) as f:
        src = split_table(f.read())
    check_funs(src)
    with open(funs, "w") as f:
        f.write(src)
    template = os.path.join(folder, "FunsExternal_Template.lean")
    with open(template) as f:
        src = complete_functions(f.read())
    write(os.path.join(folder, "FunsExternal.lean"), src)
    os.remove(template)
    print(f"models: {len(FUNCTIONS)} functions, 1 type; entry points: {len(ENTRY_POINTS)}")


if __name__ == "__main__":
    main()
