"""Rewrites the trait implementations of Funs.lean that `impl_def` cannot resolve: those that
use a default method with a loop.

Usage: python3 resolve_loop_defaults.py Funs.lean   (rewrites the file in place)

Aeneas writes a trait implementation that keeps a default method as `impl_def`, with the
field `ssz_append_fixed_slice := encode.SszEncode.ssz_append_fixed_slice.default X`, where `X`
is the implementation being defined. `impl_def` removes that reference to `X` by unfolding the
default and replacing each projection of `X` by the field's value. Two defaults of libssz have
a loop, `SszEncode::ssz_append_fixed_slice` and `SszDecode::ssz_decode_fixed_vec`: their loop
takes the whole implementation as an argument, so the reference stays and `impl_def` fails.
In libssz only the `ethereum_types` implementations use them.

For each such implementation `X`, the script adds `X.pre`: the same fields, where each field
that refers to `X` fails instead. In `X`, it passes `X.pre` instead of `X` to the two defaults
with a loop. The other defaults keep `X`, which `impl_def` resolves.

**Why the meaning is the same.** The default `ssz_append_fixed_slice` only reads `fixed_size`
and `ssz_append` of the implementation it gets, and `ssz_decode_fixed_vec` only `fixed_size`
and `from_ssz_bytes`. Those fields of `X.pre` are those of `X`. The theorems
`*.ssz_append_fixed_slice_eq` and `*.ssz_decode_fixed_vec_eq` in
`Libssz/Proofs/EthTypes.lean` prove that each rewritten field equals the default applied to
`X` itself, as Aeneas wrote it.

The script fails if a field it rewrites does not have the expected shape, or if the set of
implementations it rewrites is not exactly `EXPECTED`: a new one needs its two `_eq` theorems.
"""
import re
import sys

LOOP_DEFAULTS = {
    "ssz_append_fixed_slice": "encode.SszEncode.ssz_append_fixed_slice.default",
    "ssz_decode_fixed_vec": "decode.SszDecode.ssz_decode_fixed_vec.default",
}
# The implementations to rewrite: those of `ethereum_types`, each with its `_eq` theorem.
_TYPES = ["ethereum_types.hash.H32", "ethereum_types.hash.H64", "primitive_types.H128",
          "primitive_types.H160", "primitive_types.H256", "ethereum_types.hash.H264",
          "primitive_types.H512", "ethereum_types.hash.H520", "ethereum_types.uint.U64",
          "primitive_types.U128", "primitive_types.U256", "primitive_types.U512"]
EXPECTED = {f"{t}.Insts.Libssz{tr}Ssz{tr}" for t in _TYPES for tr in ("Encode", "Decode")}
# The number of arguments of each field that can refer to the implementation.
ARITY = {"to_ssz": 1, "ssz_append_fixed_slice": 2, "ssz_write_fixed": 2,
         "ssz_fixed_slice_to_vec": 1, "ssz_decode_fixed_vec": 1}

BLOCK = re.compile(r"@\[reducible\]\nimpl_def (\S+) :\s+((?:encode|decode)\.Ssz\w+)\s+(\S+) := \{\n"
                   r"(.*?)\n\}\n", re.S)


def fields(body):
    """The fields of an implementation, in order: (name, value)."""
    out = []
    for line in body.split("\n"):
        m = re.match(r"  (\w+) :=(.*)$", line)
        if m:
            out.append([m.group(1), m.group(2)])
        else:
            assert line.startswith("    ") and out, f"unexpected line in an impl_def: {line!r}"
            out[-1][1] += "\n" + line
    return out


def refers(value, name):
    return re.search(rf"(?<![\w.]){re.escape(name)}(?![\w.])", value) is not None


def main():
    path = sys.argv[1]
    src = open(path, encoding="utf-8").read()
    rewritten = set()

    for m in reversed(list(BLOCK.finditer(src))):
        name, trait, ty, body = m.groups()
        fs = fields(body)
        loops = [f for f, v in fs if f in LOOP_DEFAULTS and refers(v, name)]
        if not loops:
            continue
        rewritten.add(name)
        pre = []
        for f, v in fs:
            if refers(v, name):
                assert f in ARITY, f"{name}: the field {f} refers to the implementation"
                v = " fun" + " _" * ARITY[f] + " => fail .panic"
            pre.append(f"  {f} :={v}")
        new = []
        for f, v in fs:
            if f in loops:
                expected = f" {LOOP_DEFAULTS[f]}\n    {name}"
                assert v == expected, f"{name}: the field {f} is {v!r}"
                v = f" {LOOP_DEFAULTS[f]}\n    {name}.pre"
            new.append(f"  {f} :={v}")
        # `X.pre` goes before the doc comment of `X`.
        doc = src.rindex("\n/--", 0, m.start()) + 1
        assert src[doc:m.start()].endswith("-/\n") and src[doc:m.start()].count("-/") == 1, \
            f"{name}: no doc comment right before the impl_def"
        pre_def = ("/-- The implementation below, where each field that refers to it fails: "
                   "the defaults\nwith a loop read the other fields from it (see "
                   "`scripts/resolve_loop_defaults.py`). -/\n@[reducible]\n"
                   f"def {name}.pre : {trait}\n  {ty} := {{\n" + "\n".join(pre) + "\n}\n\n")
        impl = (f"@[reducible]\nimpl_def {name} : {trait}\n  {ty} := {{\n" + "\n".join(new)
                + "\n}\n")
        src = src[:doc] + pre_def + src[doc:m.start()] + impl + src[m.end():]
    assert rewritten == EXPECTED, (
        f"rewritten but not expected: {sorted(rewritten - EXPECTED)}; "
        f"expected but not rewritten: {sorted(EXPECTED - rewritten)}")
    open(path, "w", encoding="utf-8").write(src)
    print(f"resolve_loop_defaults.py: {len(rewritten)} implementations rewritten")


if __name__ == "__main__":
    main()
