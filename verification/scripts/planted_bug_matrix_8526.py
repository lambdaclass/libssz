"""Plants minimal bugs in the EIP-8526 Rust code, one at a time, and records which checks catch
each one.

Usage (from the repository root, with nothing uncommitted):

    python3 -I verification/scripts/planted_bug_matrix_8526.py [--only N ...]
        [--charon PATH] [--aeneas PATH] [--ethlib PATH] [--timeout SECONDS]

`--charon` and `--aeneas` are the binaries `make extract-eip8526` runs: by default `$CHARON` and
`$AENEAS`, or `charon` and `aeneas` in the PATH. `--ethlib` is an EthLib checkout with its Python
bindings built, for `scripts/eip8526_crosscheck.py`: by default `$ETHLIB`, or the checkout Lake
makes of the commit in `lakefile.lean` (README.md says how to build the bindings there).

Each mutation replaces one exact piece of a source file (the script fails if the piece is not
found exactly once), then runs every check, whatever the first ones give:

* `cargo`: `cargo test --release --workspace --exclude spec-tests --features eip8526`;
* `crosscheck`: the 13,445 cases of `eip8526_dump`, against EthLib's Python bindings;
* `lean`: `make extract-eip8526` on the mutated code, then `make proofs`: the proofs must still
  build and every main theorem must use only Lean's standard axioms;
* `difftest`: `make difftest-8526`: the Rust code against its Aeneas model and EthLib.

A check gives `passes`, `fails`, `TIMEOUT` (past `--timeout`) or `ERROR`. It only `fails` when its
output shows what it looks for: a failed test, a mismatch, a proof that no longer holds. Any other
failure (a build error, a missing tool, a full disk) says nothing about the bug and is an `ERROR`.

A mutation is killed when at least one check fails and none gives `TIMEOUT` or `ERROR`, which
would be its verdict instead. The last mutation is a positive control, a comment changed on the
same line: every check must pass. The exit status is 0 only if every mutation is killed and the
control passes.

The mutations are made in the checkout itself, so the script refuses to start unless
`git status --porcelain` is empty: there is then no uncommitted work to lose. Do not edit the tree
while it runs. After each mutation, also when it is interrupted, the source file, the generated
model and the LLBC are put back as they were, and the script stops if `git status` is not empty
again. The logs go to a new temporary directory, outside the repository.
"""
import argparse
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time

KECCAK = "crates/ssz-merkle/src/keccak40.rs"
MERKLE = "crates/ssz-merkle/src/merkle8526/mod.rs"
PROOF = "crates/ssz-merkle/src/merkle8526/proof.rs"
SCHEMA = "crates/ssz-merkle/src/merkle8526/schema.rs"

# (name, file, original piece, mutated piece)
MUTATIONS = [
    ("SHAKE256 domain separator 0x1f -> 0x01", KECCAK,
     "pub const SHAKE256_SUFFIX: u8 = 0x1f;",
     "pub const SHAKE256_SUFFIX: u8 = 0x01;"),
    ("uint128 packing stride: two values spread over 40 bytes, not 32 + 8 padding", MERKLE,
     "values[idx].write_le(&mut node[j * T::SIZE..(j + 1) * T::SIZE]);",
     "values[idx].write_le(&mut node[j * (40 / per_chunk)..j * (40 / per_chunk) + T::SIZE]);"),
    ("mix_in_length_40 mixes in length + 1", MERKLE,
     "hash_pair(root, &length_word_40(length))",
     "hash_pair(root, &length_word_40(length + 1))"),
    ("calculate_merkle_root_40 swaps left and right children", PROOF,
     "if (index >> i) & 1 == 1 {",
     "if (index >> i) & 1 == 0 {"),
    ("CompatibleUnion options compared with themselves only", SCHEMA,
     "if !options[i].1.is_compatible_with(options[j].1) {",
     "if !options[i].1.is_compatible_with(options[i].1) {"),
    ("SelectorClaim40 mismatch accepted in verify_merkle_proof_with_selectors_40", PROOF,
     "        if node != claim_word(&selectors[i])? {\n            return Ok(false);\n",
     "        if node != claim_word(&selectors[i])? {\n            return Ok(true);\n"),
    ("positive control: a comment reworded on the same line", KECCAK,
     "/// FIPS 202 SHAKE256 domain-separation and padding byte (`1111 || 1`, LSB-first).",
     "/// FIPS 202 SHAKE256 domain-separation and padding byte (`1111 || 1`, low bit first)."),
]

# What each check prints when it finds something wrong in the code.
FINDINGS = {
    "cargo": r"^test result: FAILED",
    "crosscheck": r"^\d+ cases, [1-9]\d* mismatches$",
    # Only what Lean says of a proof or a type that no longer holds: a missing import or object file
    # is also an `error: Libssz/...`.
    "lean": r"^error: Libssz/\S+\.lean:\d+:\d+: (?:unsolved goals|[Tt]actic |"
            r"(?:\(kernel\) )?(?:declaration )?(?:[Aa]pplication )?[Tt]ype mismatch|"
            r"Not a definitional equality|failed to synthesize|omega could not prove|"
            r"[`']?(?:simp|simp_all|dsimp)[`']? made no progress|Could not unify|"
            r"[^\n]+ is not a supported spec statement)|"
            r"^(?:error|warning): Libssz/\S+\.lean:\d+:\d+: declaration uses [`']?sorry|"
            r"^non-standard axioms: ",
    "difftest": r"\d+ cases, [1-9]\d* mismatches",
}
CHECKS = list(FINDINGS)

CODE = "verification/lean/Libssz/Eip8526/Code"
LLBC = "verification/libssz-merkle-8526.llbc"
PYCACHE = "verification/scripts/__pycache__"
PINNED_ETHLIB = "verification/lean/.lake/packages/EthLib"


def git_status():
    return subprocess.run(["git", "status", "--porcelain", "--untracked-files=normal"],
                          capture_output=True, text=True, check=True).stdout


def run(cmd, log, timeout):
    """Runs a shell command (fixed text and quoted paths only), appends its output to `log`, and
    returns its exit status, or `None` if it took longer than `timeout` seconds."""
    with open(log, "a") as out:
        out.write(f"\n$ {cmd}\n")
        out.flush()
        process = subprocess.Popen(cmd, shell=True, stdout=out, stderr=subprocess.STDOUT,
                                   start_new_session=True)
        try:
            return process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            out.write("TIMEOUT\n")
            return None
        finally:
            # The shell and everything it started: nothing may write to the tree once it is
            # being put back.
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()


def check(name, commands, log, timeout):
    """Runs the commands of a check in order and returns its result."""
    start = os.path.getsize(log)
    for cmd in commands:
        status = run(cmd, log, timeout)
        if status is None:
            return "TIMEOUT"
        if status != 0:
            with open(log, "rb") as f:
                f.seek(start)
                output = f.read().decode(errors="replace")
            if re.search(FINDINGS[name], output, re.M):
                return "fails"
            with open(log, "a") as out:
                out.write(f"ERROR: exit status {status}, and no finding of the check\n")
            return "ERROR"
    return "passes"


def commands(args, dump):
    """The commands of each check."""
    crosscheck = (f"uv run --project {shlex.quote(args.ethlib)} --no-sync python3 "
                  f"scripts/eip8526_crosscheck.py {shlex.quote(dump)}")
    extract = (f"make -C verification CHARON={shlex.quote(args.charon)} "
               f"AENEAS={shlex.quote(args.aeneas)} extract-eip8526")
    return {
        "cargo": ["cargo test --release --workspace --exclude spec-tests --features eip8526"],
        "crosscheck": ["cargo run --release -q -p libssz-types --example eip8526_dump "
                       f"--features eip8526 > {shlex.quote(dump)}", crosscheck],
        "lean": [f"rm -f {LLBC}", extract, "make -C verification proofs"],
        "difftest": ["make -C verification difftest-8526"],
    }


def restore(path, original, saved):
    """Puts back the mutated source file, the generated model and the LLBC.

    The source file gets a new modification time, so that Cargo and Make build it again. The LLBC
    keeps its old one: Make then sees that it is older than the source file."""
    with open(path, "wb") as f:
        f.write(original)
    shutil.copytree(os.path.join(saved, "Code"), CODE, dirs_exist_ok=True)
    for name in set(os.listdir(CODE)) - set(os.listdir(os.path.join(saved, "Code"))):
        os.remove(os.path.join(CODE, name))
    if os.path.exists(LLBC):
        os.remove(LLBC)
    if os.path.exists(os.path.join(saved, "llbc")):
        shutil.copy2(os.path.join(saved, "llbc"), LLBC)
    shutil.rmtree(PYCACHE, ignore_errors=True)


def verdict(results, control):
    for problem in ("TIMEOUT", "ERROR"):
        if problem in results.values():
            return problem
    killed = "fails" in results.values()
    if control:
        return "FAIL" if killed else "PASS"
    return "killed" if killed else "SURVIVED"


def parse_args():
    parser = argparse.ArgumentParser()
    parser.add_argument("--charon", default=os.environ.get("CHARON", "charon"))
    parser.add_argument("--aeneas", default=os.environ.get("AENEAS", "aeneas"))
    parser.add_argument("--ethlib", default=os.environ.get("ETHLIB", PINNED_ETHLIB))
    parser.add_argument("--only", type=int, nargs="+", metavar="N",
                        help=f"mutation numbers, from 1 to {len(MUTATIONS)}")
    parser.add_argument("--timeout", type=float, default=7200,
                        help="seconds for each command of a check (default: 7200)")
    args = parser.parse_args()
    unknown = [k for k in args.only or [] if not 1 <= k <= len(MUTATIONS)]
    if unknown:
        parser.error(f"--only: there is no mutation {', '.join(map(str, unknown))}; "
                     f"they go from 1 to {len(MUTATIONS)}")
    if not os.path.isdir("verification"):
        parser.error("run it from the repository root")
    for name in ("charon", "aeneas"):
        path = shutil.which(getattr(args, name))
        if path is None:
            parser.error(f"--{name}: {getattr(args, name)} is not an executable")
        setattr(args, name, os.path.abspath(path))
    for tool in ("cargo", "lake", "make", "uv"):
        if shutil.which(tool) is None:
            parser.error(f"{tool} is not in the PATH")
    args.ethlib = os.path.abspath(args.ethlib)
    return args


def main():
    args = parse_args()
    dirty = git_status()
    if dirty:
        sys.exit("the working tree is not clean; commit or stash these first:\n" + dirty)
    probe = subprocess.run(["uv", "run", "--project", args.ethlib, "--no-sync", "python3", "-c",
                            "from ethlib.serialization.ssz import eip8526"],
                           capture_output=True, text=True)
    if probe.returncode != 0:
        sys.exit(f"the Python bindings of {args.ethlib} do not load; build them first, see "
                 f"verification/README.md:\n{probe.stderr}")
    for k, (_, path, old, _) in enumerate(MUTATIONS, start=1):
        with open(path) as f:
            if f.read().count(old) != 1:
                sys.exit(f"mutation {k}: the piece is not in {path} exactly once")
    # A `kill` or a closed terminal must also go through the `finally` below (`nohup` ignores the
    # second one, and it stays ignored).
    for s in (signal.SIGTERM, signal.SIGHUP):
        if signal.getsignal(s) != signal.SIG_IGN:
            signal.signal(s, lambda number, _: sys.exit(128 + number))

    folder = tempfile.mkdtemp(prefix="planted_bug_8526_", dir="/tmp")
    print(f"logs: {folder}", flush=True)
    saved = os.path.join(folder, "saved")
    shutil.copytree(CODE, os.path.join(saved, "Code"))
    if os.path.exists(LLBC):
        shutil.copy2(LLBC, os.path.join(saved, "llbc"))

    rows = []
    for k, (name, path, old, new) in enumerate(MUTATIONS, start=1):
        if args.only and k not in args.only:
            continue
        log = os.path.join(folder, f"planted_bug_8526_{k}.log")
        open(log, "w").close()
        with open(path, "rb") as f:
            original = f.read()
        t0 = time.time()
        try:
            with open(path, "wb") as f:
                f.write(original.replace(old.encode(), new.encode()))
            results = {check_name: check(check_name, cmds, log, args.timeout) for check_name, cmds
                       in commands(args, os.path.join(folder, "dump.jsonl")).items()}
        finally:
            restore(path, original, saved)
        left = git_status()
        if left:
            sys.exit(f"mutation {k}: the tree did not return to its state; see {log}:\n{left}")
        result = verdict(results, name.startswith("positive control"))
        rows.append((k, name, path, results, result))
        print(f"{k}. {name}: {result} (" + ", ".join(f"{c} {results[c]}" for c in CHECKS) +
              f"; {time.time() - t0:.0f} s)", flush=True)
    print()
    print("| # | Planted bug | File | " + " | ".join(CHECKS) + " | Verdict |")
    print("|---|---|---|" + "---|" * len(CHECKS) + "---|")
    for k, name, path, results, result in rows:
        print(f"| {k} | {name} | `{os.path.basename(path)}` | " +
              " | ".join(results[c] for c in CHECKS) + f" | {result} |")
    sys.exit(0 if all(r[4] in ("killed", "PASS") for r in rows) else 1)


if __name__ == "__main__":
    main()
