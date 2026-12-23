"""Checks that the committed Lean model is the one that Charon and Aeneas give for the Rust code.

Usage: make extract && python3 -I scripts/check_extraction.py
     (from verification/, in a git checkout: compares the `Code/` directories with HEAD)

Three things in the comments change without the model changing, and are ignored: the line numbers
of the Rust source, the hash that Cargo puts in the path of a file that `build.rs` writes, and
the versions of the dependencies (there is no committed `Cargo.lock`; if another version has
other code, the definitions differ).
"""
import difflib
import re
import subprocess
import sys

CODE = [f"lean/Libssz/{d}Code" for d in ("", "Merkle/", "MerkleNeon/", "SszTypes/")]

LINES = re.compile(r"\blines \d+:\d+-\d+:\d+")
BUILD = re.compile(r"'[^'\n]*/build/([\w-]+)-?/?[0-9a-f]{16}/out/")
REGISTRY = re.compile(r"/registry/src/[^/'\n]+/([\w-]+?)-\d+\.\d+[^/'\n]*/")


def mask(text):
    """The text without what may change in its comments."""
    text = REGISTRY.sub(r"/<\1>/", LINES.sub("lines _", text))
    return BUILD.sub(r"'<build of \1>/", text)


def git(*args):
    return subprocess.run(["git", *args], check=True, capture_output=True, text=True).stdout


def main():
    committed = set(git("ls-tree", "-r", "--name-only", "HEAD", "--", *CODE).split())
    present = set(git("ls-files", "--cached", "--others", "--exclude-standard", "--", *CODE).split())
    assert committed, "there is no committed model"
    drift = 0
    for path in sorted(committed | present):
        old = git("show", f"HEAD:./{path}") if path in committed else ""
        try:
            with open(path) as file:
                new = file.read()
        except FileNotFoundError:
            new = ""
        diff = list(difflib.unified_diff(mask(old).splitlines(), mask(new).splitlines(),
                                         f"committed/{path}", f"extracted/{path}", lineterm=""))
        if diff or (path in committed) != (path in present):
            drift += 1
            print("\n".join(diff[:80]) or f"{path}: only on one side")
    if drift:
        sys.exit(f"{drift} files of the model are not what the Rust code gives: run "
                 "`make extract` and commit lean/")
    print(f"the model is up to date: {len(committed)} files")


if __name__ == "__main__":
    main()
