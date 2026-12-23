"""Tests of what the scripts do with the holes another extraction already defines.

Usage: python3 -B -m unittest discover -s verification/scripts     (from the repository root)

They need neither Lean nor Aeneas: the holes below are the text Aeneas writes for them in the
FunsExternal template of libssz-merkle, and the definitions they are compared with are the ones
in `lean/Libssz/Code/`.
"""
import os
import re
import unittest
from unittest import mock

import complete_externals_merkle as merkle
import link

CODEC_EXTERNALS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean",
                               "Libssz", "Code", "FunsExternal.lean")

HEADER = """-- This is a template file: rename it to "FunsExternal.lean" and fill the holes.
module
public import Aeneas
public import Libssz.Merkle.Code.Types
open libssz_merkle
"""

# The holes of libssz-merkle that the codec already defines.
REUSED = """\
/-- [core::slice::{[T]}::as_chunks]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 1399:4-1399:96
    Name pattern: [core::slice::{[@T]}::as_chunks]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::as_chunks"]
axiom core.slice.Slice.as_chunks
  {T : Type _} (N : Std.Usize) :
  Slice T → Result ((Slice (Array T N)) × (Slice T))

/-- [alloc::vec::{alloc::vec::Vec<T>}::reserve]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1468:4-1468:48
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::reserve]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::reserve"]
axiom alloc.vec.Vec.reserve
  {T : Type _} (A : Type _) :
  alloc.vec.Vec T → Std.Usize → Result (alloc.vec.Vec T)

/-- [ethereum_types::uint::{ethereum_types::uint::U64}::to_little_endian]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/uint-0.10.2/src/uint.rs', lines 766:3-766:55; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/ethereum-types-0.15.1/src/uint.rs', lines 19:0-22:1
    Name pattern: [ethereum_types::uint::{ethereum_types::uint::U64}::to_little_endian]
    Visibility: public -/
@[rust_fun
  "ethereum_types::uint::{ethereum_types::uint::U64}::to_little_endian"]
axiom ethereum_types.uint.U64.to_little_endian
  : ethereum_types.uint.U64 → Result (Array Std.U8 8#usize)

/-- [primitive_types::{primitive_types::U128}::to_little_endian]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/uint-0.10.2/src/uint.rs', lines 766:3-766:55; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/primitive-types-0.13.1/src/lib.rs', lines 39:0-43:1
    Name pattern: [primitive_types::{primitive_types::U128}::to_little_endian]
    Visibility: public -/
@[rust_fun "primitive_types::{primitive_types::U128}::to_little_endian"]
axiom primitive_types.U128.to_little_endian
  : primitive_types.U128 → Result (Array Std.U8 16#usize)

/-- [primitive_types::{primitive_types::U256}::to_little_endian]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/uint-0.10.2/src/uint.rs', lines 766:3-766:55; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/primitive-types-0.13.1/src/lib.rs', lines 44:0-48:1
    Name pattern: [primitive_types::{primitive_types::U256}::to_little_endian]
    Visibility: public -/
@[rust_fun "primitive_types::{primitive_types::U256}::to_little_endian"]
axiom primitive_types.U256.to_little_endian
  : primitive_types.U256 → Result (Array Std.U8 32#usize)

/-- [primitive_types::{primitive_types::U512}::to_little_endian]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/uint-0.10.2/src/uint.rs', lines 766:3-766:55; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/primitive-types-0.13.1/src/lib.rs', lines 49:0-53:1
    Name pattern: [primitive_types::{primitive_types::U512}::to_little_endian]
    Visibility: public -/
@[rust_fun "primitive_types::{primitive_types::U512}::to_little_endian"]
axiom primitive_types.U512.to_little_endian
  : primitive_types.U512 → Result (Array Std.U8 64#usize)
"""
REUSED_NAMES = re.findall(r"^axiom (\S+)", REUSED, re.M)

U512 = "primitive_types.U512.to_little_endian"
U512_PATH = "primitive_types::{primitive_types::U512}::to_little_endian"
U512_TYPE = "primitive_types.U512 → Result (Array Std.U8 64#usize)"


def hole(path, declaration):
    return f"/-- [{path}]:\n    Visibility: public -/\n{declaration}"


def template():
    """A FunsExternal template of libssz-merkle: every hole except the ones of the `ssz` crate."""
    own = [hole(f"core::{name}", signature.rstrip("\n"))
           for name, signature, _ in merkle.FUNCTIONS]
    own += [hole(name.replace(".", "::"), f"axiom {name}\n  {signature}")
            for name, signature, _ in merkle.ETH]
    own += [hole(name.replace(".", "::"), f"axiom {name}\n {signature}")
            for name, signature, _ in merkle.WIDE]
    return "\n\n".join([HEADER.rstrip("\n")] + own + [REUSED])


def block(name):
    """The block of `REUSED` that declares `name`."""
    return next(b for b in REUSED.split("\n\n") if f"\naxiom {name}\n" in b)


class RootDefs(unittest.TestCase):
    def test_every_root_definition_is_read(self):
        with open(CODEC_EXTERNALS, encoding="utf-8") as f:
            names = re.findall(r"^(?:def|abbrev) (\S+)", f.read(), re.M)
        self.assertEqual(sorted(link.root_defs(CODEC_EXTERNALS)), sorted(names))

    def test_path_and_signature(self):
        defs = link.root_defs(CODEC_EXTERNALS)
        self.assertEqual(defs[U512], (U512_PATH, f": {U512_TYPE}"))
        self.assertEqual(
            defs["core.slice.Slice.as_chunks"],
            ("core::slice::{[T]}::as_chunks",
             "{T : Type _} (N : Std.Usize) : "
             "Slice T → Result ((Slice (Array T N)) × (Slice T))"))


class ReusedHoles(unittest.TestCase):
    def setUp(self):
        # The template has no hole of the `ssz` crate, so there is nothing to look up in CODEC.
        patch = mock.patch.multiple(merkle, CODEC=("codec", {}), RENAMES={}, COUNTS={},
                                    AT_ROOT=link.root_defs(CODEC_EXTERNALS))
        patch.start()
        self.addCleanup(patch.stop)

    def mutated(self, old, new, src=None):
        src = template() if src is None else src
        self.assertEqual(src.count(old), 1, f"{old!r} is not in the template exactly once")
        return src.replace(old, new)

    def assert_drift(self, src, name, *details):
        with self.assertRaises(SystemExit) as failure:
            merkle.complete_functions(src)
        message = str(failure.exception)
        for text in (f"`{name}` is not the declaration", *details):
            self.assertIn(text, message)

    def test_the_same_declaration_is_reused(self):
        out = merkle.complete_functions(template())
        self.assertNotIn("axiom", out)
        self.assertEqual(merkle.COUNTS, {"already defined": len(REUSED_NAMES)})
        self.assertIn(U512, REUSED_NAMES)
        for name in REUSED_NAMES:
            self.assertIn(f"-- `{name}`: defined by another extraction", out)
            self.assertNotIn(f"def {name}\n", out)

    def test_another_signature_of_a_wide_instruction(self):
        old = "axiom core.core_arch.x86.avx512f._mm512_add_epi32\n  : "
        src = self.mutated(old, old + "Std.I32 → ")
        with self.assertRaisesRegex(AssertionError, "_mm512_add_epi32 changed"):
            merkle.complete_functions(src)

    def test_line_breaks_do_not_matter(self):
        src = self.mutated(f"axiom {U512}\n  : {U512_TYPE}",
                           f"axiom {U512} :\n  primitive_types.U512 → Result\n"
                           "    (Array Std.U8 64#usize)")
        self.assertNotIn("axiom", merkle.complete_functions(src))

    def test_another_return_type(self):
        for result in ("Bool", "(Array Std.U8 32#usize)"):
            with self.subTest(result=result):
                drifted = f"primitive_types.U512 → Result {result}"
                self.assert_drift(self.mutated(U512_TYPE, drifted), U512,
                                  f"expected signature: : {U512_TYPE}",
                                  f"actual signature:   : {drifted}")

    def test_another_binder(self):
        src = self.mutated("{T : Type _} (N : Std.Usize) :", "{T : Type _} {N : Std.Usize} :")
        self.assert_drift(src, "core.slice.Slice.as_chunks",
                          "expected signature: {T : Type _} (N : Std.Usize) :",
                          "actual signature:   {T : Type _} {N : Std.Usize} :")

    def test_another_rust_path(self):
        drifted = U512_PATH.replace("little", "big")
        self.assert_drift(self.mutated(f"/-- [{U512_PATH}]:", f"/-- [{drifted}]:"), U512,
                          f"expected path:      {U512_PATH}", f"actual path:        {drifted}")

    def test_every_reused_hole_is_checked(self):
        for name in REUSED_NAMES:
            original = block(name)
            path = link.DOC.match(original.split("\n")[0]).group(1)
            drifts = {
                "signature": original[:original.rindex("→")] + "→ Result Bool",
                "path": original.replace(f"/-- [{path}]:", f"/-- [{path}_other]:"),
            }
            for what, drifted in drifts.items():
                with self.subTest(name=name, drift=what):
                    self.assert_drift(self.mutated(original, drifted), name)

    def test_another_width_of_as_fixed_bytes(self):
        src = self.mutated("ethereum_types.hash.H32 → Result (Array Std.U8 4#usize)",
                           "ethereum_types.hash.H32 → Result (Array Std.U8 5#usize)")
        with self.assertRaisesRegex(AssertionError, r"H32\.as_fixed_bytes changed"):
            merkle.complete_functions(src)

    def test_an_unknown_hole(self):
        src = template() + "\n" + hole("core::unknown", "axiom core.unknown : Result Bool\n")
        with self.assertRaisesRegex(AssertionError, "an axiom was left without a model"):
            merkle.complete_functions(src)


class LinkBlocks(unittest.TestCase):
    def link(self, src, **options):
        return link.link_blocks(src, "own::", [], {}, linkable=lambda path: False, **options)

    def test_at_root(self):
        at_root = {"other.f": ("other::f", "(n : Nat) : Result Nat")}
        same = hole("other::f", "axiom other.f\n  (n : Nat) :\n  Result Nat")
        self.assertNotIn("axiom", self.link(same, at_root=at_root))
        for old, new in (("Result Nat", "Result Bool"), ("(n : Nat)", "(n : Int)"),
                         ("[other::f]", "[other::g]")):
            with self.subTest(drift=new), self.assertRaisesRegex(SystemExit, r"`other\.f`"):
                self.link(same.replace(old, new), at_root=at_root)

    def test_without_at_root_the_hole_stays(self):
        src = hole("other::f", "axiom other.f : Result Nat")
        self.assertEqual(self.link(src), src)


if __name__ == "__main__":
    unittest.main()
