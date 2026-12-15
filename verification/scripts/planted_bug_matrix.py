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
# mode:
#   "extract+lean": run `make extract-merkle` then `lake build <target>` -> MUST FAIL
#   "cargo":        run `cargo test -p <target> --all-features --lib` -> MUST FAIL
#   "freshness":    run `make extract-merkle` then `git diff --exit-code` -> MUST FAIL
#   "manifest":     run `python3 scripts/check_manifest.py` -> MUST FAIL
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


def main() -> int:
    wt = pathlib.Path(tempfile.mkdtemp(prefix="ssz40-planted-wt-"))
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

        killed = 0
        t0_all = time.time()
        for bug_id, rel, old, new, mode, target in BUGS:
            t0 = time.time()
            run(["git", "checkout", "--", "."], cwd=wt)
            shutil.rmtree(wt_lake / "build" / "lib" / "lean" / "Libssz", ignore_errors=True)
            shutil.copytree(MAIN_LAKE / "build" / "lib" / "lean" / "Libssz", wt_lake / "build" / "lib" / "lean" / "Libssz")

            apply_replace(wt / rel, old, new)

            if mode == "extract+lean":
                ext = run(["make", "extract-merkle"], cwd=wt / "verification", env=env)
                if ext.returncode != 0:
                    verdict = f"KILLED at extraction (rc={ext.returncode})"
                    ok = True
                else:
                    bld = run(["lake", "build", target], cwd=wt / "verification" / "lean", env=env)
                    ok = bld.returncode != 0
                    verdict = f"KILLED by Lean `{target}` (rc={bld.returncode})" if ok else "SURVIVED!"
            elif mode == "cargo":
                tst = run(["cargo", "test", "-p", target, "--all-features", "--lib"], cwd=wt, env=env)
                ok = tst.returncode != 0
                verdict = f"KILLED by cargo test (rc={tst.returncode})" if ok else "SURVIVED!"
            elif mode == "freshness":
                ext = run(["make", "extract-merkle"], cwd=wt / "verification", env=env)
                diff = run(["git", "diff", "--exit-code", "--", "verification/lean/Libssz/Merkle/Code"], cwd=wt, env=env)
                ok = (ext.returncode != 0) or (diff.returncode != 0)
                verdict = "KILLED by freshness diff gate" if ok else "SURVIVED!"
            elif mode == "manifest":
                chk = run(["python3", "scripts/check_manifest.py"], cwd=wt / "verification", env=env)
                ok = chk.returncode != 0
                verdict = f"KILLED by check_manifest.py (rc={chk.returncode})" if ok else "SURVIVED!"
            else:
                raise ValueError(mode)

            dt = time.time() - t0
            print(f"[{bug_id}] {verdict} ({dt:.1f}s)", flush=True)
            if not ok:
                print(f"ERROR: Planted bug {bug_id} SURVIVED!", file=sys.stderr)
                return 1
            killed += 1

        print(f"\nGATE 4 PLANTED-BUG KILL MATRIX PASSED: {killed}/{len(BUGS)} (100%) killed in {time.time() - t0_all:.1f}s.")
        return 0
    finally:
        run(["git", "worktree", "remove", "--force", str(wt)], cwd=ROOT)
        shutil.rmtree(wt, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
