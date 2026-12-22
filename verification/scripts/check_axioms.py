"""Checks the output of `lake env lean Axioms.lean` (read from stdin).

Fails unless Lean reported exactly the theorems that Axioms.lean lists, and all of them use
only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`): in particular no
`sorryAx` and no `axiom` of the model.

Lean prints one report per `#print axioms`, in order, with the full name of the declaration.
The n-th report must be for the n-th directive: its name is the directive's identifier in the
namespace of its `open N in`, or else in one that the file has open. The identifier is already
the full name if nothing is open, or if it starts like an open namespace (`Libssz.A.x` after
`open Libssz.B`). This is stricter than Lean, which looks in all these places: a theorem cannot
be replaced by one with the same short name from somewhere else. No declaration may be reported
twice, there must be at least one directive, and Lean must print nothing but the reports.

Usage: lake env lean Axioms.lean 2>&1 | python3 -I ../scripts/check_axioms.py Axioms.lean
"""
import collections
import re
import sys

STANDARD = {"propext", "Classical.choice", "Quot.sound"}

# A name may contain `'`, and the list may wrap over several lines.
REPORT = re.compile(
    r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])$", re.M)

# The commands that Axioms.lean may use, one per line (after any `open … in`). `namespace` is not
# one of them: inside `namespace N`, Lean prints an axiom called `N.propext` as `propext`.
# An `open` takes one namespace, although Lean allows more: the second word of
# `open A namespace N` starts another command, and is not a name.
NAME = r"\s+(?!(?:in|scoped|hiding)(?:\s|$))[^\W\d][\w.'!?]*"
OPEN_IN = re.compile(rf"\s*open({NAME})\s+in(?=\s|$)")
COMMAND = re.compile(rf"\s*(#print\s+axioms|import|open|section|end)((?:{NAME})*)\s*")

DOC_LINE_COMMENT = re.compile(r"/-[-!]\s*--")


def strip_comments(text):
    """Removes the comments (`-- …`, `/- … -/`, `/-! … -/` and `/-- … -/`) but keeps every line
    break.

    Rejects a `/-` inside a block comment, which Axioms.lean does not need. Lean nests them, but
    not always: `/-/-` opens one comment, not two. Rejects also a `--` right after `/-!` or `/--`:
    there Lean skips the rest of the line, even a `-/`.
    """
    kept, inside, i = [], False, 0
    while i < len(text):
        if not inside and text.startswith("--", i):
            i = (text + "\n").index("\n", i)
        elif text.startswith("/-", i):
            if inside:
                sys.exit("nested comment")
            if DOC_LINE_COMMENT.match(text, i):
                sys.exit("line comment at the start of a doc comment")
            # `/--` and `/-!` are tokens: the `-` of `/--/` does not close the comment.
            inside, i = True, i + (3 if text.startswith(("/--", "/-!"), i) else 2)
        elif inside and text.startswith("-/", i):
            inside, i = False, i + 2
            kept.append(" ")
        else:
            if not inside or text[i] == "\n":
                kept.append(text[i])
            i += 1
    if inside:
        sys.exit("unterminated comment")
    return "".join(kept)


def directives(text):
    """The `#print axioms` of a Lean file, each as its line, its identifier and the full names
    that it may stand for (see the top of the file).

    Stops at any command it does not know: skipping one that changes the scope would give the
    wrong names. An `open` must name one namespace, in full.
    """
    found = []
    scopes = [[]]  # the namespaces that the file and each `section` in it have open
    local = []  # what `open … in` opens, for the next directive only
    for number, line in enumerate(strip_comments(text).split("\n"), 1):
        rest = line
        while match := OPEN_IN.match(rest):
            local.append(match[1].strip())
            rest = rest[match.end():]
        if not rest.strip():
            continue
        match = COMMAND.fullmatch(rest)
        command, names = (match[1].split()[0], match[2].split()) if match else ("", [])
        # `section A.B` starts two sections, and `end A.B` ends two.
        parts = names[0].split(".") if names else [""]
        if command == "#print" and len(names) == 1:
            visible = local or sum(scopes, [])
            if not visible or names[0].startswith(tuple(n.split(".")[0] + "." for n in visible)):
                visible = [""]
            found.append((number, names[0], [f"{n}.{names[0]}".lstrip(".") for n in visible]))
            local = []
        elif command == "import" and len(names) == 1 and not local:
            pass
        elif command == "open" and len(names) == 1 and not local:
            scopes[-1] += names
        elif command == "section" and len(names) <= 1 and not local:
            scopes += [[] for _ in parts]
        elif command == "end" and len(names) <= 1 and not local and len(parts) < len(scopes):
            del scopes[-len(parts):]
        else:
            sys.exit(f"line {number}: unsupported command: {line.strip()}")
    if local:
        sys.exit("dangling open ... in at end of file")
    return found


def main():
    # For Lean a lone `\r` does not end a line, so Python must not turn it into `\n`.
    with open(sys.argv[1], encoding="utf-8", newline="") as file:
        expected = directives(file.read())
    out = sys.stdin.read()
    reports = REPORT.findall(out)
    names = [name for name, _ in reports]

    problems = [f"unexpected output: {l}" for l in REPORT.sub("", out).splitlines() if l.strip()]
    for name, axioms in reports:
        used = {a.strip() for a in axioms.split(",")} if axioms else set()
        if used - STANDARD:
            problems.append(f"non-standard axioms: {name}: {', '.join(sorted(used - STANDARD))}")

    if not expected:
        problems.append("no #print axioms directives found")
    if len(names) != len(expected):
        problems.append(f"expected {len(expected)} axiom reports, got {len(names)}")
    for number, _, candidates in expected:
        if not set(candidates) & set(names):
            problems.append(f"missing report: {' or '.join(candidates)} (line {number})")
    listed = {candidate for _, _, candidates in expected for candidate in candidates}
    problems += [f"unexpected report: {name}" for name in names if name not in listed]
    problems += [f"reported {count} times: {name}"
                 for name, count in collections.Counter(names).items() if count > 1]
    for (number, identifier, candidates), name in zip(expected, names):
        if name not in candidates:
            problems.append(f"first mismatch: line {number} lists {identifier}, got {name}")
            break

    for problem in problems:
        print(problem)
    print(f"{len(names)} theorems, {'CHECK FAILED' if problems else 'only standard axioms'}")
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main()
