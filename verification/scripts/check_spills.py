"""Checks that the compiled AVX-512 kernel keeps its vectors in registers.

Usage: python3 -I scripts/check_spills.py   (from verification/, on any host with Cargo)

Sixteen lanes of state and schedule take 24 registers of 32. If the compiler keeps some of them
in memory instead, every test still passes and the kernel is slower. This compiles the
crate for x86-64 and counts the accesses of `avx512::hash_layer` to 64-byte vectors in its stack
frame. Rust 1.95 leaves 4, all outside the rounds. The AVX2 kernel is not checked: its 24
vectors do not fit in 16 registers.
"""
import glob
import os
import re
import shutil
import subprocess
import sys

TARGET = "x86_64-unknown-linux-gnu"
OUT = "../target/spills"
LIMIT = 24


def body(asm):
    """The instructions of `avx512::hash_layer`."""
    names = re.findall(r"^(\S*avx512\S*hash_layer\S*):$", asm, re.M)
    assert len(names) == 1, f"expected one avx512::hash_layer: {names}"
    start = asm.index(f"\n{names[0]}:\n")
    return asm[start:asm.index(".cfi_endproc", start)].splitlines()


def main():
    shutil.rmtree(OUT, ignore_errors=True)  # an older build would leave a second file
    subprocess.run(["cargo", "rustc", "--release", "--lib", "--target", TARGET, "--target-dir",
                    os.path.abspath(OUT), "--", "--emit", "asm", "-C", "codegen-units=1"],
                   cwd="../crates/ssz-merkle", check=True)
    files = glob.glob(f"{OUT}/{TARGET}/release/**/libssz_merkle*.s", recursive=True)
    assert len(files) == 1, f"expected one assembly file: {files}"
    with open(files[0]) as file:
        lines = body(file.read())
    zmm = [line for line in lines if "%zmm" in line]
    assert len(zmm) > 1000, f"this does not look like the kernel: {len(zmm)} instructions"
    spills = [line for line in zmm if re.search(r"\(%r[sb]p\)", line)]
    print(f"{len(zmm)} vector instructions, {len(spills)} of them on the stack")
    if len(spills) > LIMIT:
        sys.exit(f"more than {LIMIT}: the kernel keeps vectors in memory")


if __name__ == "__main__":
    main()
