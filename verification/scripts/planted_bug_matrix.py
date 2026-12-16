#!/usr/bin/env python3
"""Deterministic planted-bug kill matrix in an isolated git worktree."""

import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parents[2]
MAIN_LAKE = ROOT / "verification" / "lean" / ".lake"


def run(cmd, cwd, env=None, timeout=300):
    return subprocess.run(
        cmd,
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def apply_replace(path: pathlib.Path, old: str, new: str, count: int = 1):
    s = path.read_text(encoding="utf-8")
    if old not in s:
        raise RuntimeError(f"Pattern not found in {path}: {old!r}")
    s2 = s.replace(old, new, count)
    assert s2 != s
    path.write_text(s2, encoding="utf-8")


# Each bug: (id, rel_file, old, new, mode, target)
# `mode` names the gate that has to catch the bug. A gate is a list of steps: the last one is
# the check, and the ones before it only prepare it.
#   "extract+lean": `make extract-merkle`, then `lake build <target>`
#   "cargo":        `cargo test --no-run`, then `cargo test -p <target> --all-features --lib`
#   "freshness":    `make extract-merkle`, then `git diff --exit-code` on the extracted code
#   "manifest":     `python3 scripts/check_manifest.py`
# A bug counts as killed only if every preparation step passes and the check fails. Any other
# failure (no `charon`, a dependency that does not resolve, code that no longer compiles) says
# nothing about the bug. For the same reason every gate must first pass with no bug planted:
# a gate that fails on the unmodified tree would "kill" all of its bugs.
BUGS = [
    (
        "01_domain_suffix_confusion",
        "crates/ssz-merkle/src/keccak40.rs",
        "pub const SHAKE256_SUFFIX: u8 = 0x1f;",
        "pub const SHAKE256_SUFFIX: u8 = 0x01;",
        "extract+lean",
        "Libssz.Merkle.Proofs.Keccak40",
    ),
    (
        "02_pad_bit_missing",
        "crates/ssz-merkle/src/keccak40.rs",
        "        a16: 0x8000_0000_0000_0000,",
        "        a16: 0,",
        "extract+lean",
        "Libssz.Merkle.Proofs.Keccak40",
    ),
    (
        "03_round_constant_corrupt",
        "crates/ssz-merkle/src/keccak40.rs",
        "    0x8000_0000_8000_8008,",
        "    0x8000_0000_8000_8009,",
        "extract+lean",
        "Libssz.Merkle.Proofs.Keccak40",
    ),
    (
        "04_rotation_offset_corrupt",
        "crates/ssz-merkle/src/keccak40.rs",
        "        a24: rotl(a.a24, 14),",
        "        a24: rotl(a.a24, 15),",
        "extract+lean",
        "Libssz.Merkle.Proofs.Keccak40",
    ),
    (
        "05_output_lane_truncation",
        "crates/ssz-merkle/src/keccak40.rs",
        "        lane_byte(s.a4, 56),",
        "        0,",
        "extract+lean",
        "Libssz.Merkle.Proofs.Keccak40",
    ),
    (
        "06_pair_lr_swap",
        "crates/ssz-merkle/src/keccak40.rs",
        "    compress_80_to_40(left, right, SHAKE256_SUFFIX)",
        "    compress_80_to_40(right, left, SHAKE256_SUFFIX)",
        "extract+lean",
        "Libssz.Merkle.Proofs.Keccak40",
    ),
    (
        "07_zero_table_byte_flip",
        "crates/ssz-merkle/build.rs",
        "        zh_shake[i] = keccak40::shake256_pair_40(&zh_shake[i - 1], &zh_shake[i - 1]);",
        "        zh_shake[i] = keccak40::shake256_pair_40(&zh_shake[i - 1], &zh_shake[i - 1]);\n        if i == 1 { zh_shake[i][0] ^= 1; }",
        "extract+lean",
        "Libssz.Merkle.Proofs.Zero40",
    ),
    (
        "08_packing_mode_confusion",
        "crates/ssz-merkle/src/merkle40.rs",
        "        PackingMode40::Padded32 => pack_padded32_40(values),\n        PackingMode40::Packed40 => pack_packed40(values),",
        "        PackingMode40::Padded32 => pack_packed40(values),\n        PackingMode40::Packed40 => pack_padded32_40(values),",
        "extract+lean",
        "Libssz.Merkle.Proofs.Pack40",
    ),
    (
        "09_byte_array_basic_bug",
        "crates/ssz-merkle/src/merkle40.rs",
        "    #[inline]\n    fn is_basic_type_40() -> bool {\n        false\n    }\n}\n\n/// 40-byte SSZ root of a `ProgressiveByteList`",
        "    #[inline]\n    fn is_basic_type_40() -> bool {\n        true\n    }\n}\n\n/// 40-byte SSZ root of a `ProgressiveByteList`",
        "cargo",
        "libssz-merkle",
    ),
    (
        "10_drop_length_mixin",
        "crates/ssz-merkle/src/merkle40.rs",
        "    let chunks = pack_40(mode, data);\n    let root = merkleize_progressive_40(hasher, &chunks);\n    mix_in_length_40(hasher, &root, data.len())",
        "    let chunks = pack_40(mode, data);\n    merkleize_progressive_40(hasher, &chunks)",
        "extract+lean",
        "Libssz.Merkle.Proofs.Pack40",
    ),
    (
        "11_trailing_zero_active_fields",
        "crates/ssz-merkle/src/merkle40.rs",
        "    if !active_fields[active_fields.len() - 1] {\n        return Err(Merkle40Error::InvalidActiveFields);\n    }",
        "    if active_fields.len() > 256 {\n        return Err(Merkle40Error::InvalidActiveFields);\n    }",
        "extract+lean",
        "Libssz.Merkle.Proofs.Pack40",
    ),
    (
        "12_union_selector_zero",
        "crates/ssz-merkle/src/eip8141.rs",
        "pub fn decode_transaction_payload(data: &[u8]) -> Result<TransactionPayload, Merkle40Error> {\n    if data.is_empty() {\n        return Err(Merkle40Error::InvalidEncoding);\n    }\n    if data[0] != UNION_SELECTOR_BASIC {",
        "pub fn decode_transaction_payload(data: &[u8]) -> Result<TransactionPayload, Merkle40Error> {\n    if data.is_empty() {\n        return Err(Merkle40Error::InvalidEncoding);\n    }\n    if data[0] != UNION_SELECTOR_BASIC && data[0] != 0 {",
        "extract+lean",
        "Libssz.Merkle.Proofs.Eip8141Decode",
    ),
    (
        "13_non_monotonic_offsets",
        "crates/ssz-merkle/src/eip8141.rs",
        "        if off < prev || off > data.len() {",
        "        if off > data.len() {",
        "extract+lean",
        "Libssz.Merkle.Proofs.Eip8141Decode",
    ),
    (
        "14_stale_extraction",
        "crates/ssz-merkle/src/keccak40.rs",
        "pub const SHAKE256_SUFFIX: u8 = 0x1f;",
        "pub const SHAKE256_SUFFIX: u8 = 0x01;",
        "freshness",
        "git-diff",
    ),
    (
        "15_manifest_omission",
        "verification/lean/Axioms.lean",
        "open Libssz.Merkle.Eip8141 in\n#print axioms checked_tx_root_shake256_padded32_binding\n",
        "",
        "manifest",
        "check_manifest.py",
    ),
    (
        "16_sorry_injection",
        "verification/lean/Libssz/Merkle/Proofs/Eip8141.lean",
        "  checked_transaction_root_40_binding _ () Shake256Hasher40.lawful shake256_320Bytes_size\n    .Padded32 raw1 raw2 root h1 h2",
        "  by sorry",
        "manifest",
        "check_manifest.py",
    ),
]


def gate_steps(mode: str, target: str, wt: pathlib.Path):
    """The steps of a gate, as (label, command, cwd). The last one is the check."""
    verification = wt / "verification"
    extract = ("make extract-merkle", ["make", "extract-merkle"], verification)
    if mode == "extract+lean":
        return [extract, (f"lake build {target}", ["lake", "build", target], verification / "lean")]
    if mode == "cargo":
        test = ["cargo", "test", "-p", target, "--all-features", "--lib"]
        return [("cargo test --no-run", test + ["--no-run"], wt), ("cargo test", test, wt)]
    if mode == "freshness":
        diff = ["git", "diff", "--exit-code", "--", "verification/lean/Libssz/Merkle/Code"]
        return [extract, ("git diff --exit-code", diff, wt)]
    if mode == "manifest":
        return [("check_manifest.py", ["python3", "scripts/check_manifest.py"], verification)]
    raise ValueError(mode)


def run_gate(mode: str, target: str, wt: pathlib.Path, env):
    """Runs a gate up to its first failing step. Returns that step's label and result, or
    (None, None) if every step passed."""
    for label, cmd, cwd in gate_steps(mode, target, wt):
        r = run(cmd, cwd=cwd, env=env)
        if r.returncode != 0:
            return label, r
    return None, None


def tail(r, lines: int = 15) -> str:
    out = (r.stdout + r.stderr).strip().splitlines()
    return "\n".join("    " + line for line in out[-lines:])


def main() -> int:
    # Resolved, because Charon records a generated file (`zero_hashes.rs`, under the target
    # directory) relative to the workspace only if both paths agree, and orders the model by
    # source file. On macOS the temporary directory is behind a symlink (`/var`), so without
    # this the model would come out reordered and the freshness gate would always fail.
    wt = pathlib.Path(tempfile.mkdtemp(prefix="ssz40-planted-wt-")).resolve()
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(wt / "target")
    try:
        r = run(["git", "worktree", "add", "--detach", str(wt), "HEAD"], cwd=ROOT)
        if r.returncode != 0:
            raise RuntimeError(f"git worktree add failed: {r.stderr}")

        wt_lake = wt / "verification" / "lean" / ".lake"
        wt_lake.mkdir(parents=True, exist_ok=True)
        os.symlink(MAIN_LAKE / "packages", wt_lake / "packages")
        shutil.copytree(MAIN_LAKE / "build", wt_lake / "build")

        def reset():
            run(["git", "checkout", "--", "."], cwd=wt)
            shutil.rmtree(wt_lake / "build" / "lib" / "lean" / "Libssz", ignore_errors=True)
            shutil.copytree(MAIN_LAKE / "build" / "lib" / "lean" / "Libssz", wt_lake / "build" / "lib" / "lean" / "Libssz")

        # Positive control: with no bug planted, every gate passes.
        gates = list(dict.fromkeys((mode, target) for _, _, _, _, mode, target in BUGS))
        for mode, target in gates:
            reset()
            failed, r = run_gate(mode, target, wt, env)
            if failed is not None:
                print(
                    f"ERROR: positive control failed: with no bug planted, gate `{mode}` ({target}) "
                    f"fails at `{failed}` (rc={r.returncode}), so it cannot show that a bug is caught.\n{tail(r)}",
                    file=sys.stderr,
                )
                return 1
        print(f"Positive control passed: all {len(gates)} gates pass with no bug planted.", flush=True)

        killed = 0
        t0_all = time.time()
        for bug_id, rel, old, new, mode, target in BUGS:
            t0 = time.time()
            reset()
            apply_replace(wt / rel, old, new)

            check = gate_steps(mode, target, wt)[-1][0]
            failed, r = run_gate(mode, target, wt, env)
            dt = time.time() - t0
            if failed is None:
                print(f"[{bug_id}] SURVIVED! ({dt:.1f}s)", flush=True)
                print(f"ERROR: Planted bug {bug_id} SURVIVED!", file=sys.stderr)
                return 1
            if failed != check:
                print(f"[{bug_id}] INCONCLUSIVE ({dt:.1f}s)", flush=True)
                print(
                    f"ERROR: planted bug {bug_id}: `{failed}` failed (rc={r.returncode}) before `{check}` "
                    f"could run, so nothing shows that the bug was caught.\n{tail(r)}",
                    file=sys.stderr,
                )
                return 1
            print(f"[{bug_id}] KILLED by `{check}` (rc={r.returncode}) ({dt:.1f}s)", flush=True)
            killed += 1

        print(f"\nGATE 4 PLANTED-BUG KILL MATRIX PASSED: {killed}/{len(BUGS)} (100%) killed in {time.time() - t0_all:.1f}s.")
        return 0
    finally:
        run(["git", "worktree", "remove", "--force", str(wt)], cwd=ROOT)
        shutil.rmtree(wt, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
