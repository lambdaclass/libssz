"""Rewrites one comparison in the LLBC of `mix_in_active_fields`, so that Aeneas translates it.

Usage: python3 patch_active_fields.py IN.llbc OUT.llbc

`mix_in_active_fields` (crates/ssz-merkle/src/lib.rs) checks

    assert!(active_fields.last() == Some(&true), ...);

rustc promotes `&Some(&true)` to a constant, and the check calls
`<Option<&bool> as PartialEq>::eq(&last, promoted)`. Aeneas then fails on the loop after it
with "Could not match the contexts", because the region of the `&bool` inside the `Option` is
still in its context at the loop. Written as `active_fields.last().copied() == Some(true)`, the
function translates, but libssz is not changed for the tools.

This script replaces the three statements of that comparison

    _p = read {promoted_const}
    _r = &(*_p)
    _b = <Option<&bool> as PartialEq>::eq(move _a, move _r)      with _a = &_last

by the match that the comparison computes:

    match _last { None => _b = false, Some => _b = copy (*(_last as Some).0) }

and drops `_a = &_last`, the borrow that only `eq` read. Each branch of the match then ends
`_last`, which is not used again, so that Aeneas can join the two branches.

**Why the meaning is the same.** `eq` on two `Option`s is `false` when exactly one is `None`
and compares the contents when both are `Some`. The right side is `Some(&true)`, so the result
is `false` for `None`, and for `Some(p)` it is `<&bool as PartialEq>::eq(&p, &&true)`, that is
`*p == true`, which is `*p`. Neither `eq` nor reading the constant can panic or has another
effect, and `_p` and `_r` are not read again.

The script finds each part of the pattern by the names and ids of the declarations it uses,
checks that the constant is `&Some(&true)` (its initializer builds exactly that), and fails if
any part differs, so a change in the Rust code or in Charon stops the extraction here.
"""
import json
import sys

FUN = [{"Ident": ["libssz_merkle", 0]}, {"Ident": ["mix_in_active_fields", 0]}]
PROMOTED = FUN + [{"Builtin": ["PromotedConst", 0]}]
OPTION_EQ = ([{"Ident": ["core", 0]}, {"Ident": ["option", 0]}], {"Ident": ["eq", 0]})
SLICE_LAST = ([{"Ident": ["core", 0]}, {"Ident": ["slice", 0]}], {"Ident": ["last", 0]})
BOOL = {"Scalar": "Bool"}
ISIZE = {"Scalar": {"Integer": {"Signed": "Isize"}}}
OPTION = [{"Ident": ["core", 0]}, {"Ident": ["option", 0]}, {"Ident": ["Option", 0]}]


def fail(msg):
    sys.exit(f"patch_active_fields.py: {msg}")


def get(x):
    """The content of a hash-consed node, written `{"Untagged": content}` in an LLBC file
    made with `--no-dedup-serialized-ast`."""
    return x["Untagged"] if isinstance(x, dict) and set(x) == {"Untagged"} else x


def node(x):
    return {"Untagged": x}


def name(decl):
    return decl["item_meta"]["name"] if decl else None


def named(decl, prefix_last):
    n = name(decl)
    prefix, last = prefix_last
    return n is not None and n[:len(prefix)] == prefix and n[-1] == last


def local(place):
    k = place.get("kind")
    return k.get("Local") if isinstance(k, dict) else None


def assign(st):
    return st["kind"].get("Assign") if isinstance(st["kind"], dict) else None


def call_of(st):
    return st["kind"].get("Call") if isinstance(st["kind"], dict) else None


def callee(call):
    f = call["call"]["func"].get("Regular")
    return f["kind"].get("Fun") if f else None


def check_promoted(tr, g):
    """Fails unless global `g` is `&Some(&true)`: its initializer stores `true`, borrows it,
    wraps the borrow in variant 1 (`Some`) of `core::option::Option`, and returns a borrow of
    that."""
    call = get(tr["global_decls"][g]["value"])[0].get("Call")
    init = tr["fun_decls"][call[0]["kind"]["Fun"]] if call else None
    if name(init) != PROMOTED:
        fail("the promoted constant has no initializer of its own")
    steps = [st["kind"] for st in init["body"]["Structured"]["body"]["statements"]
             if not (isinstance(st["kind"], dict)
                     and set(st["kind"]) & {"StorageLive", "StorageDead"})]
    if len(steps) != 6 or steps[5] != "Return" \
            or any(not isinstance(k, dict) or "Assign" not in k for k in steps[:5]):
        fail("the promoted constant is not five assignments")
    (d4, v4), (d3, v3), (d2, v2), (d1, v1), (d0, v0) = [k["Assign"] for k in steps[:5]]
    const = v4.get("Use", [{}])[0].get("Const")
    if not const or get(const)[0] != {"Bool": True}:
        fail("the promoted constant does not store `true`")
    if v3.get("Ref", {}).get("place", {}).get("kind") != d4["kind"]:
        fail("the promoted constant does not borrow its `true`")
    proj = v2.get("Ref", {}).get("place", {}).get("kind", {}).get("Projection")
    if not proj or proj[0]["kind"] != d3["kind"] or proj[1] != "Deref":
        fail("the promoted constant does not reborrow its `&true`")
    agg = v1.get("Aggregate")
    adt = agg[0].get("Adt") if agg else None
    type_name = name(tr["type_decls"][adt[0]["id"]]) if adt else None
    if not adt or type_name != OPTION or adt[1] != 1 or len(agg[1]) != 1 \
            or agg[1][0].get("Move", {}).get("kind") != d2["kind"]:
        fail("the promoted constant is not `Some(&true)`")
    if v0.get("Ref", {}).get("place", {}).get("kind") != d1["kind"] or d0["kind"] != {"Local": 0}:
        fail("the promoted constant does not return `&Some(&true)`")


def main():
    text = open(sys.argv[1], encoding="utf-8").read()
    # Without deduplication, every node of the new statement can be written in full.
    if '"Deduplicated"' in text:
        fail("the LLBC file is deduplicated: run Charon with --no-dedup-serialized-ast")
    doc = json.loads(text)
    tr = doc["translated"]
    funs = tr["fun_decls"]

    found = [f for f in funs if name(f) == FUN]
    if len(found) != 1:
        fail(f"expected one `mix_in_active_fields`, found {len(found)}")
    body = found[0]["body"]["Structured"]
    stmts = body["body"]["statements"]
    locals_ = {loc["index"]: loc for loc in body["locals"]["locals"]}

    promoted = [i for i, g in enumerate(tr["global_decls"]) if name(g) == PROMOTED]
    if len(promoted) != 1:
        fail(f"expected one promoted constant #0 of the function, found {len(promoted)}")
    check_promoted(tr, promoted[0])

    # `_p = read {promoted_const}; _r = &(*_p); _b = Option::eq(move _a, move _r)`
    hits = []
    for i in range(len(stmts) - 2):
        a1, a2, c = assign(stmts[i]), assign(stmts[i + 1]), call_of(stmts[i + 2])
        if not a1:
            continue
        use = a1[1].get("Use")
        read = use[0].get("Read") if use else None
        if not read or read["kind"].get("Global", {}).get("id") != promoted[0]:
            continue
        p = local(a1[0])
        ref = a2[1].get("Ref") if a2 else None
        proj = ref["place"]["kind"].get("Projection") if ref else None
        if not ref or ref["kind"] != "Shared" or not proj or local(proj[0]) != p \
                or proj[1] != "Deref":
            fail("the promoted constant is not reborrowed as `&(*_p)`")
        if not c or callee(c) is None or not named(funs[callee(c)], OPTION_EQ):
            fail("the promoted constant is not passed to `<Option as PartialEq>::eq`")
        args = c["call"]["args"]
        if len(args) != 2 or any("Move" not in a for a in args) \
                or local(args[1]["Move"]) != local(a2[0]):
            fail("`eq` does not take `(move _a, move _r)`")
        hits.append((i, local(args[0]["Move"]), c["dest"], p, local(a2[0])))
    if len(hits) != 1:
        fail(f"expected one comparison with the promoted constant, found {len(hits)}")
    i, a, dest, p, r = hits[0]

    # `_a = &_last`, with `_last = <[bool]>::last(..)`, earlier in the same block.
    defs_a = [assign(st) for st in stmts[:i] if assign(st) and local(assign(st)[0]) == a]
    if len(defs_a) != 1 or "Ref" not in defs_a[0][1] \
            or defs_a[0][1]["Ref"]["kind"] != "Shared" \
            or local(defs_a[0][1]["Ref"]["place"]) is None:
        fail("the left side of `eq` is not `&_last`")
    last = defs_a[0][1]["Ref"]["place"]
    calls = [call_of(st) for st in stmts[:i] if call_of(st)
             and local(call_of(st)["dest"]) == local(last)]
    if len(calls) != 1 or callee(calls[0]) is None \
            or not named(funs[callee(calls[0])], SLICE_LAST):
        fail("the compared value is not the result of `<[T]>::last`")

    # The types: `_last : Option<&bool>`, and `_b : bool`.
    opt = get(locals_[local(last)]["ty"]).get("Adt")
    if not opt or len(opt["generics"]["types"]) != 1:
        fail("`_last` is not an `Option<_>`")
    ref_ty = opt["generics"]["types"][0]
    ref = get(ref_ty).get("Ref")
    if not ref or ref[2] != "Shared" or get(ref[1]) != BOOL:
        fail("`_last` is not an `Option<&bool>`")
    bool_ty = ref[1]
    if get(locals_[local(dest)]["ty"]) != BOOL:
        fail("`eq` does not write a `bool`")

    # The `Copy` implementation of `bool`, from the copies of a `bool` in the function.
    impls = []

    def find(x):
        if isinstance(x, dict):
            cp = x.get("Copy")
            if isinstance(cp, list) and len(cp) == 2 \
                    and get(cp[0]["ty"]) == BOOL:
                impls.append(cp[1])
            for v in x.values():
                find(v)
        elif isinstance(x, list):
            for v in x:
                find(v)
    find(body)
    if len({json.dumps(c, sort_keys=True) for c in impls}) != 1:
        fail("expected copies of a `bool` with one `Copy` implementation")

    # New statement and block ids, after those of the function.
    ids = []

    def collect(x):
        if isinstance(x, dict):
            if isinstance(x.get("id"), int) and ("statements" in x or "comments_before" in x):
                ids.append(x["id"])
            for v in x.values():
                collect(v)
        elif isinstance(x, list):
            for v in x:
                collect(v)
    collect(body)
    next_id = iter(range(max(ids) + 1, max(ids) + 100))

    span = stmts[i + 2]["span"]
    last_place = last

    def stmt(kind):
        return {"span": span, "id": next(next_id), "kind": kind, "comments_before": []}

    def block(statements):
        return {"span": span, "id": next(next_id), "statements": statements}

    def variant(v):
        adt = {"id": opt["id"], "generics": {"regions": [], "types": [ref_ty],
                                             "const_generics": [], "trait_refs": []},
               "builtin": None}
        return node([{"Discriminant": [adt, v]}, node(ISIZE)])

    # `*(_last as Some).0`: variant 1 of `Option`, field 0, then the dereference.
    content = {"kind": {"Projection": [
        {"kind": {"Projection": [last_place, {"Field": [1, 0]}]}, "ty": ref_ty}, "Deref"]},
        "ty": bool_ty}
    none = stmt({"Assign": [dest, {"Use": [
        {"Const": node([{"Bool": False}, bool_ty])}, "Yes"]}]})
    some = stmt({"Assign": [dest, {"Use": [{"Copy": [content, impls[0]]}, "Yes"]}]})
    match = stmt({"Switch": {
        "data": {"scrutinee": {"Discriminant": last_place},
                 "branches": [[variant(0), 0], [variant(1), 1]], "fallback": None},
        "branches": [block([none, stmt({"StorageDead": local(last)})]),
                     block([some, stmt({"StorageDead": local(last)})])]}})
    # `_a` was only the argument of `eq`: its borrow of `_last` goes too, since Aeneas cannot
    # match on a value that is still borrowed.
    uses = []

    def find_local(x, n):
        if isinstance(x, dict):
            if x.get("kind") == {"Local": n} and "ty" in x:
                uses.append(x)
            for v in x.values():
                find_local(v, n)
        elif isinstance(x, list):
            for v in x:
                find_local(v, n)
    find_local(body["body"], a)
    if len(uses) != 2:
        fail(f"`_a` is used {len(uses)} times, not twice (`_a = &_last` and `eq`)")
    # `_p` and `_r` are read only by the three statements that the match replaces.
    for n, what in ((p, "_p"), (r, "_r")):
        uses.clear()
        find_local(body["body"], n)
        if len(uses) != 2:
            fail(f"`{what}` is used {len(uses)} times, not twice (in the comparison)")
    # `_last` is not used after the comparison, so the match can end it in each branch: then
    # both branches leave the same context, which Aeneas needs to join them.
    uses.clear()
    find_local(stmts[i + 3:], local(last))
    if uses:
        fail("`_last` is used after the comparison")
    j = [k for k, st in enumerate(stmts) if assign(st) and local(assign(st)[0]) == a]
    stmts[i:i + 3] = [match]
    del stmts[j[0]]
    json.dump(doc, open(sys.argv[2], "w", encoding="utf-8"))
    print("patch_active_fields.py: `active_fields.last() == Some(&true)` is now a match")


if __name__ == "__main__":
    main()
