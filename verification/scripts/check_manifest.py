#!/usr/bin/env python3
"""Verify theorem manifest, axiom purity, and absence of proof shortcuts."""

import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "verification" / "lean"
# Where Lake checks out the EthLib commit pinned in `lake-manifest.json`.
ETHLIB_DIR = LEAN_DIR / ".lake" / "packages" / "EthLib"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

REQUIRED_THEOREMS = [
    # Scalar Keccak-f[1600] 80B -> 40B equivalence
    "Libssz.Merkle.Keccak40.keccak_f1600.spec",
    "Libssz.Merkle.Keccak40.compress_80_to_40.spec",
    "Libssz.Merkle.Keccak40.shake256_pair_40.spec",
    "Libssz.Merkle.Keccak40.keccak_pair_40.spec",
    # Zero tables and lawful hashers
    "Libssz.Merkle.shake256ZeroRow_eq",
    "Libssz.Merkle.keccakZeroRow_eq",
    "Libssz.Merkle.Shake256Hasher40.lawful",
    "Libssz.Merkle.Keccak40Hasher.lawful",
    "Libssz.Merkle.layer_in_place_40.spec",
    # 40-byte Merkleization and packing
    "Libssz.Merkle.merkleize_40.spec",
    "Libssz.Merkle.merkleize_progressive_40.spec",
    "Libssz.Merkle.pack_40.spec",
    # EIP-8141 root refinement and canonical decoding
    "Libssz.Merkle.Eip8141.transaction_root_40.spec",
    "Libssz.Merkle.Eip8141.receipt_root_40.spec",
    "Libssz.Merkle.Eip8141.decode_transaction.spec",
    "Libssz.Merkle.Eip8141.decode_receipt.spec",
    # Generic and all 8 concrete end-to-end collision-resistance theorems
    "Libssz.Merkle.Eip8141.checked_transaction_root_40_binding",
    "Libssz.Merkle.Eip8141.checked_receipt_root_40_binding",
    "Libssz.Merkle.Eip8141.checked_tx_root_shake256_padded32_binding",
    "Libssz.Merkle.Eip8141.checked_tx_root_shake256_packed40_binding",
    "Libssz.Merkle.Eip8141.checked_tx_root_keccak320_padded32_binding",
    "Libssz.Merkle.Eip8141.checked_tx_root_keccak320_packed40_binding",
    "Libssz.Merkle.Eip8141.checked_receipt_root_shake256_padded32_binding",
    "Libssz.Merkle.Eip8141.checked_receipt_root_shake256_packed40_binding",
    "Libssz.Merkle.Eip8141.checked_receipt_root_keccak320_padded32_binding",
    "Libssz.Merkle.Eip8141.checked_receipt_root_keccak320_packed40_binding",
    # Non-vacuity witnesses
    "Libssz.Merkle.Eip8141.checked_transaction_root_40_nonvacuous",
    "Libssz.Merkle.Eip8141.checked_receipt_root_40_nonvacuous",
]

SSZ40_PROOF_FILES = [
    LEAN_DIR / "Libssz" / "Merkle" / "Proofs" / f"{name}.lean"
    for name in [
        "Keccak40",
        "Zero40",
        "Hasher40",
        "Tree40",
        "Pack40",
        "Eip8141Root",
        "Eip8141Decode",
        "Eip8141",
    ]
]

ETHLIB_SSZ40_FILES = [
    ETHLIB_DIR / "EthLib" / "Cryptography" / "Hash" / "Keccak320.lean",
    ETHLIB_DIR / "EthLib" / "Cryptography" / "Proofs" / "Hash" / "Keccak320.lean",
    ETHLIB_DIR / "EthLib" / "Serialization" / "Ssz" / "Merkle" / "Scheme40.lean",
    ETHLIB_DIR / "EthLib" / "Serialization" / "Proofs" / "Ssz" / "Merkle" / "CompactTree40.lean",
    ETHLIB_DIR / "EthLib" / "Cryptography" / "Proofs" / "Merkle" / "RandomOracle40.lean",
    ETHLIB_DIR / "EthLib" / "Serialization" / "Proofs" / "Ssz" / "Codec" / "Binding40.lean",
]

FORBIDDEN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.MULTILINE)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("bv_decide", re.compile(r"\bbv_decide\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("unsafe", re.compile(r"^\s*unsafe\b", re.MULTILINE)),
]


def strip_comments(src: str) -> str:
    # Strip nested /- ... -/ block comments and -- line comments.
    out = []
    i = 0
    depth = 0
    n = len(src)
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def check_forbidden(files: list[pathlib.Path]) -> list[str]:
    errors = []
    for f in files:
        if not f.exists():
            errors.append(f"Missing file: {f}")
            continue
        clean = strip_comments(f.read_text(encoding="utf-8"))
        for label, rx in FORBIDDEN_PATTERNS:
            for m in rx.finditer(clean):
                line_no = clean[: m.start()].count("\n") + 1
                errors.append(f"Forbidden `{label}` in {f}:{line_no}")
    return errors


def check_axioms() -> list[str]:
    errors = []
    proc = subprocess.run(
        ["lake", "env", "lean", "Axioms.lean"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        errors.append(f"`lake env lean Axioms.lean` failed (rc={proc.returncode}):\n{proc.stderr}\n{proc.stdout}")
        return errors

    found: dict[str, set[str]] = {}
    rx_deps = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")
    rx_none = re.compile(r"'([^']+)'\s+does not depend on any axioms")
    for m in rx_deps.finditer(proc.stdout):
        thm = m.group(1)
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        found[thm] = axs
        bad = axs - ALLOWED_AXIOMS
        if bad:
            errors.append(f"Disallowed axioms on {thm}: {sorted(bad)}")
    for m in rx_none.finditer(proc.stdout):
        found[m.group(1)] = set()

    for req in REQUIRED_THEOREMS:
        if req not in found:
            errors.append(f"Missing required theorem in Axioms.lean output: {req}")

    if not errors:
        print(f"Verified {len(found)} theorems in Axioms.lean ({len(REQUIRED_THEOREMS)} required SSZ-40 theorems); all use only {sorted(ALLOWED_AXIOMS)}.")
    return errors


def main() -> int:
    errors = []
    files = list(SSZ40_PROOF_FILES)
    if ETHLIB_DIR.exists():
        files.extend(ETHLIB_SSZ40_FILES)
    errors.extend(check_forbidden(files))
    errors.extend(check_axioms())
    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1
    print("Manifest and axiom integrity gate PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
