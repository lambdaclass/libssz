"""Plants bugs in the kernels, in their model and in the instruction models, one at a time, and
fails if the check that should notice one does not.

Usage: python3 -I scripts/planted_bugs.py [rust] [proof] [model]
     (from verification/; all three by default)

* `rust`: a bug in crates/ssz-merkle/src must make the tests of the crate fail. Needs every x86
  kernel: a CPU with SHA-NI, AVX2 and AVX-512, or Intel SDE as Cargo's runner.
* `proof`: the same kind of bug in the Aeneas model must make the proofs fail.
* `model`: a wrong instruction in the hand-written models must make `difftest-merkle` fail. Needs
  the same as `rust`.

Each check must also pass without any bug, or its failures would mean nothing. The files are
restored at the end, also on an error.
"""
import os
import subprocess
import sys

CRATE = "../crates/ssz-merkle"
SRC = f"{CRATE}/src"
FUNS = "lean/Libssz/Merkle/Code/Funs.lean"
WIDE = "lean/Libssz/Merkle/WideIntrinsics.lean"

# (what, file, text, replacement). The text must be there; every occurrence is replaced.
RUST = [
    ("AVX2: Σ1 rotates by 24, not 25", f"{SRC}/avx2.rs", "rotate::<25, 7>", "rotate::<24, 8>"),
    ("AVX-512: `T1` keeps the `d` of the round", f"{SRC}/avx512.rs", "sub(next, d)", "sub(next, c)"),
    ("AVX2: a group starts at node k, not 2k", f"{SRC}/avx2.rs", "[2 * k..]", "[k..]"),
    ("AVX2: the last digests are swapped", f"{SRC}/avx2.rs",
     "_mm256_extracti128_si256::<1>(f3)", "_mm256_extracti128_si256::<1>(f2)"),
    ("AVX-512: another truth table for Ch", f"{SRC}/avx512.rs", "0xca", "0xac"),
    ("AVX-512: another truth table for Maj", f"{SRC}/avx512.rs", "0xe8", "0xe0"),
    ("AVX-512: a node of the last pairs is read twice", f"{SRC}/avx512.rs", "i + 24", "i + 16"),
    ("AVX-512: the initial value is not added", f"{SRC}/avx512.rs",
     "digests(add_quad(abcd, abcd0)", "digests(add_quad(abcd, splat_quad(&INITIAL_ABCD))"),
    ("no `zero_hash` past the end", f"{SRC}/x86.rs",
     "    } else {\n        zero_hash\n", "    } else {\n        &nodes[nodes.len() - 1]\n"),
    ("the memory accesses need alignment", f"{SRC}/x86.rs", "_mm_loadu_si128", "_mm_load_si128"),
    ("the SHA-NI kernel starts one parent late", f"{SRC}/x86.rs",
     "shani::hash_layer(below, level, in_place, zero_hash, k)",
     "shani::hash_layer(below, level, in_place, zero_hash, k + 1)"),
    ("SHA-NI: the third pair reads the second", f"{SRC}/shani.rs", "start(a2, b2)", "start(a2, b1)"),
    ("a level of three nodes is taken for a single pair", f"{SRC}/x86.rs", ".len() == 2 && cpu.sha",
     ".len() / 2 == 1 && cpu.sha"),
]
PROOF = [
    ("AVX2: σ0 shifts by 4, not 3", FUNS, "avx2._mm256_srli_epi32 3#i32", "avx2._mm256_srli_epi32 4#i32"),
    ("AVX-512: σ1 shifts by 9, not 10", FUNS, "_mm512_srli_epi32 10#u32", "_mm512_srli_epi32 9#u32"),
    ("AVX-512: another truth table for Ch", FUNS, "_mm512_ternarylogic_epi32 202#i32",
     "_mm512_ternarylogic_epi32 172#i32"),
    ("no check that a pair is left for the group", FUNS,
     "then ok (x86.Groups.Avx512, x86.AVX512_MIN_WITH_SHA)", "then ok (x86.Groups.Avx512, 0#usize)"),
    ("the rest starts at the first parent plus one", FUNS,
     "then shani.hash_layer below level1 in_place zero_hash k",
     "then shani.hash_layer below level1 in_place zero_hash 1#usize"),
]
MODEL = [
    ("the shuffle takes the bytes of the first block", WIDE, "/ 16 * 16", "* 0"),
    ("the high unpack is the low one", WIDE, "Wide.unpackHi32 a b", "Wide.unpackLo32 a b"),
    ("a subtraction the other way round", WIDE, "a[l] - b[l]", "b[l] - a[l]"),
    ("a rotation by one more", WIDE, "(UInt32.ofNat (imm % 32))", "(UInt32.ofNat (imm % 32 + 1))"),
    ("the halves of `_mm256_set_m128i` are swapped", WIDE,
     "def _mm256_set_m128i (hi lo : M128)", "def _mm256_set_m128i (lo hi : M128)"),
    ("an insertion into the next block", WIDE, "l.val / 4 = imm % 4", "l.val / 4 = (imm + 1) % 4"),
    ("a truth table read backwards", WIDE, "imm.testBit j", "imm.testBit (7 - j)"),
]


def run(command, cwd, **env):
    done = subprocess.run(command, cwd=cwd, env=os.environ | env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    # SDE stopping the program is not a test that fails.
    if "Pin mapping" in done.stdout:
        sys.exit(f"{done.stdout[-4000:]}\nthe emulator failed, not the check")
    return done.returncode == 0, done.stdout


# Each check gives (the bug could be tried, it passes, output).
def rust():
    built, out = run(["cargo", "test", "--lib", "--no-run"], CRATE)
    if not built:
        return False, False, out
    return True, *run(["cargo", "test", "--lib"], CRATE, LIBSSZ_REQUIRE_KERNELS="sha,avx2,avx512")


def proof():
    built, out = run(["lake", "build", "Libssz.Merkle.Code.Funs"], "lean")
    if not built:
        return False, False, out
    return True, *run(["lake", "build", "Libssz.Merkle.Proofs.Dispatch"], "lean")


def model():
    built, out = run(["lake", "build", "difftest-merkle"], "lean")
    if not built:
        return False, False, out
    return True, *run(["cargo", "test", "--test", "merkle", "wide_intrinsics"], "difftest-merkle")


CHECKS = {"rust": (rust, RUST), "proof": (proof, PROOF), "model": (model, MODEL)}


def main(names):
    missed = 0
    for name in names or CHECKS:
        check, bugs = CHECKS[name]
        tried, passes, out = check()
        if not (tried and passes):
            sys.exit(f"{out[-4000:]}\n{name}: the check does not pass without any bug")
        for what, path, old, new in bugs:
            with open(path) as file:
                source = file.read()
            assert old in source, f"{path} no longer has {old!r}: update this script"
            try:
                with open(path, "w") as file:
                    file.write(source.replace(old, new))
                tried, passes, out = check()
            finally:
                with open(path, "w") as file:
                    file.write(source)
            if not tried:
                sys.exit(f"{out[-4000:]}\n{name}: this bug does not compile: {what}")
            missed += passes
            print(f"{name}: {'MISSED' if passes else 'caught'}: {what}", flush=True)
    if missed:
        sys.exit(f"{missed} planted bugs were not caught")


if __name__ == "__main__":
    main(sys.argv[1:])
