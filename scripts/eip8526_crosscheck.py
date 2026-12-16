"""Checks libssz's EIP-8526 SHAKE256/320 outputs against EthLib's Python bindings.

The cases come from `cargo run --release -p libssz-types --features eip8526 --example
eip8526_dump`, one JSON object per line, each with the answer libssz gave. This script asks
EthLib the same question and counts the mismatches. Run it from an EthLib checkout whose
bindings include `ethlib.serialization.ssz.eip8526`:

    cd <EthLib> && uv run --no-sync python3 -I <libssz>/scripts/eip8526_crosscheck.py <dump.jsonl>

The dump is read from standard input when no file (or `-`) is given. Before anything is asked of
EthLib, the dump must hold at least one case of every kind and every type family below: an empty
or truncated dump is refused, so that it cannot pass by having nothing to compare.

Exit status 0 when every case agrees; 1 on a mismatch, or on an empty or incomplete dump.
"""

import json
import sys
from collections import Counter

# Every `kind` that `eip8526_dump` writes.
REQUIRED_KINDS = {
    "root",
    "tagged_root",
    "chunks_root",
    "proof",
    "multiproof",
    "branch",
    "helpers",
}

# The `(kind, name)` pairs that cover each type family and the valid proofs.
REQUIRED_NAMES = {
    ("root", "vector"),
    ("root", "list"),
    ("root", "progressive_list"),
    ("root", "byte_vector"),
    ("root", "byte_list"),
    ("root", "bitvector"),
    ("root", "bitlist"),
    ("root", "progressive_bitlist"),
    ("root", "container"),
    ("root", "list_of_containers"),
    ("root", "progressive_container"),
    ("root", "compatible_union"),
    ("tagged_root", "union"),
    ("proof", "valid"),
    ("multiproof", "valid"),
}


def value(v):
    """A dumped value as the bindings take it: bytes from hex, integers from little-endian hex."""
    if isinstance(v, dict):
        if set(v) == {"bytes"}:
            return {"bytes": bytes.fromhex(v["bytes"])}
        if set(v) == {"uint_le"}:
            return {"uint": int.from_bytes(bytes.fromhex(v["uint_le"]), "little")}
        return {k: value(x) for k, x in v.items()}
    if isinstance(v, list):
        return [value(x) for x in v]
    return v


def nodes(hexes):
    return [bytes.fromhex(h) for h in hexes]


def outcome(refused, call):
    """`call()`'s result, or "error" when EthLib refuses the input with `refused`."""
    try:
        result = call()
    except refused:
        return "error"
    return result.hex() if isinstance(result, bytes) else result


def read_cases(stream):
    """The cases of the dump, one JSON object per non-blank line, with their line numbers."""
    cases = []
    for line_number, line in enumerate(stream, 1):
        if line.strip():
            cases.append((line_number, json.loads(line)))
    return cases


def coverage_problems(cases):
    """Why the dump cannot stand for libssz's outputs: empty, or missing a kind or a family."""
    if not cases:
        return ["empty dump: no cases"]
    kinds = {case["kind"] for _, case in cases}
    names = {(case["kind"], case.get("name")) for _, case in cases}
    problems = []
    missing_kinds = sorted(REQUIRED_KINDS - kinds)
    if missing_kinds:
        problems.append("incomplete dump: no case of kind " + ", ".join(missing_kinds))
    missing_names = sorted(REQUIRED_NAMES - names)
    if missing_names:
        problems.append("incomplete dump: no case of " +
                        ", ".join(f"{kind}/{name}" for kind, name in missing_names))
    return problems


def check(case, eip8526, refused):
    kind = case["kind"]
    if kind == "root":
        got = outcome(refused, lambda: eip8526.hash_tree_root(case["type"], value(case["value"])))
    elif kind == "tagged_root":
        got = outcome(refused, lambda: eip8526.hash_tree_root_tagged(case["type"], value(case["value"])))
    elif kind == "chunks_root":
        got = outcome(refused, lambda: eip8526.merkleize_chunks(nodes(case["chunks"]), case["limit"]))
    elif kind == "proof":
        got = outcome(refused, lambda: eip8526.verify_merkle_proof(
            bytes.fromhex(case["leaf"]), nodes(case["branch"]), case["index"],
            bytes.fromhex(case["root"])))
    elif kind == "multiproof":
        got = outcome(refused, lambda: eip8526.verify_merkle_multiproof(
            nodes(case["leaves"]), nodes(case["proof"]), case["indices"],
            bytes.fromhex(case["root"])))
    elif kind == "branch":
        got = outcome(refused, lambda: [n.hex() for n in eip8526.compute_merkle_proof(
            case["type"], value(case["value"]), case["index"])])
    elif kind == "helpers":
        got = outcome(refused, lambda: [n.hex() for n in eip8526.compute_merkle_multiproof(
            case["type"], value(case["value"]), case["indices"])])
    else:
        raise ValueError(f"unknown case kind {kind}")
    return got


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "-"
    if path == "-":
        cases = read_cases(sys.stdin)
    else:
        with open(path) as dump:
            cases = read_cases(dump)
    problems = coverage_problems(cases)
    if problems:
        for problem in problems:
            print(problem, file=sys.stderr)
        sys.exit(1)

    # Only once the dump is known to be complete: EthLib is needed for the answers alone.
    from ethlib.errors import SszError
    from ethlib.serialization.ssz import eip8526

    counts = Counter()
    mismatches = 0
    for line_number, case in cases:
        got = check(case, eip8526, SszError)
        counts[case["kind"]] += 1
        if got != case["rust"]:
            mismatches += 1
            if mismatches <= 20:
                print(f"line {line_number} ({case.get('name', case['kind'])}): "
                      f"libssz {case['rust']!r}, EthLib {got!r}")
    total = sum(counts.values())
    print(", ".join(f"{kind}: {n}" for kind, n in sorted(counts.items())))
    print(f"{total} cases, {mismatches} mismatches")
    sys.exit(1 if mismatches else 0)


if __name__ == "__main__":
    main()
