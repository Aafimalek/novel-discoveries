#!/usr/bin/env python3
"""Replay the exact ordered wide intervals and ordinary certificate controls."""
import argparse
from collections import Counter, defaultdict
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


MODELS_SHA = "c41a06b604aa0840b0f9652061e2980a662d987304c572a2a8b8178bb75fa47c"
CHECKER = Path(__file__).resolve().parents[1] / "check_sep_bb.py"
UNIT_UPPER = (0,) * 7 + (-1, 1)
DIGITS = (-1, 0, 1)
CORNERS = tuple(product((148, 149), (4, 61)))


def normalized(vector):
    return next((v for v in vector if v), 0) > 0


def read_wide_models(path):
    blob = path.read_bytes()
    assert sha256(blob).hexdigest() == MODELS_SHA
    output = {}
    for model in json.loads(blob)["duties"]:
        band = model["branch"]
        if band not in {"low45", "high6"}:
            continue
        rows = {(tuple(a), rhs) for a, rhs in model["rows"]}
        terminal_rows = (
            ((0, 1, -1), -1), ((0, -1, 1), 1),
            ((0, -1, 0), -148), ((0, 0, 1), 150), ((-1, 0, 0), -88),
            ((1, -1, 0), -4 if band == "low45" else -6),
        )
        assert {((0,) * 6 + a, rhs) for a, rhs in terminal_rows} <= rows
        output[model["id"]] = model
    assert Counter(m["branch"] for m in output.values()) == {"low45": 122, "high6": 122}
    return output


def offset(tail, x, e):
    return sum(tail) * x - tail[0] * e + tail[2]


def check_clusters():
    groups = defaultdict(list)
    tails = tuple(product(DIGITS, repeat=3))
    for tail in tails:
        q, _, d = tail
        groups[sum(tail), -q].append((d, tail))
    ordered = [tuple(tail for _, tail in sorted(group)) for _, group in sorted(groups.items())]
    assert Counter(map(len, ordered)) == {1: 6, 2: 6, 3: 3}
    for cluster in ordered:
        d = [tail[2] for tail in cluster]
        assert d == list(range(d[0], d[-1] + 1))
    adjacent = defaultdict(list)
    for before, after in zip(ordered, ordered[1:]):
        nearest = min(offset(after[0], x, e) - offset(before[-1], x, e)
                      for x, e in CORNERS)
        adjacent[sum(before[0]) == sum(after[0])].append(nearest)
    assert min(adjacent[True]) == 3 and min(adjacent[False]) == 24
    top_only = [tail for tail in tails if normalized(tail)]
    assert len(top_only) == 13
    for tail in top_only:
        values = [offset(tail, x, e) for x, e in CORNERS]
        assert min(values) >= 1 or max(values) <= -1

    prefixes = [a for a in product(DIGITS, repeat=6) if normalized(a)]
    full_forms = {a + tail for a in prefixes for tail in tails}
    full_forms.update((0,) * 6 + tail for tail in top_only)
    assert full_forms == {c for c in product(DIGITS, repeat=9) if normalized(c)}
    assert len(prefixes) == 364 and len(full_forms) == 9841
    print("All 9,841 normalized forms recovered, including 13 automatic top-only forms.")
    print("364 prefix groups, 2,548 (prefix,k) groups, and 5,460 (prefix,k,q) clusters.")
    print("Each prefix has 15 ordered clusters. Adjacent offset gaps are at least 3 within k and 24 across k.")
    return ordered


def conflict(left, right, equality):
    """A negative decision on the earlier form contradicts a positive next form."""
    assert tuple(b - a for a, b in zip(left, right, strict=True)) == UNIT_UPPER
    return {"farkas": [
        [["sep", left, -1], "1"], [["sep", right, 1], "1"], [["src", equality], "1"],
    ]}


def split(form, positive, negative):
    assert normalized(form)
    return {"sep": form, "pos": positive, "neg": negative}


def receipt_tree(prefix, clusters, equality):
    assert normalized(prefix)
    tree = {"open": True}
    for cluster in reversed(clusters):
        forms = tuple(prefix + tail for tail in cluster)
        first, last = forms[0], forms[-1]
        if len(forms) == 2:
            tree = split(last, conflict(first, last, equality), tree)
        if len(forms) == 3:
            middle = forms[1]
            interior = split(middle, conflict(first, middle, equality), conflict(middle, last, equality))
            tree = split(last, interior, tree)
        tree = split(first, {"open": True}, tree)
    return tree


def verify_slabs(tree, prefix, clusters):
    """Determine each open slab directly from the original path signs."""
    ordered = [prefix + tail for cluster in clusters for tail in cluster]
    index = {form: i for i, form in enumerate(ordered)}
    positions = [0]
    for cluster in clusters:
        positions.append(positions[-1] + len(cluster))
    expected = {(i - 1, i) for i in positions}
    observed = []
    stack = [(tree, -1, len(ordered))]
    while stack:
        node, negative, positive = stack.pop()
        if "open" in node:
            observed.append((negative, positive))
        if "sep" in node:
            n = index[node["sep"]]
            stack.append((node["pos"], negative, min(positive, n)))
            stack.append((node["neg"], max(negative, n), positive))
    assert len(observed) == len(set(observed)) == 16 and set(observed) == expected


def first_conflict(node):
    if "farkas" in node:
        return node["farkas"]
    if "sep" in node:
        return first_conflict(node["neg"]) or first_conflict(node["pos"])
    return None


def replay(models_path, path, doc, expected):
    blob = gzip.compress(json.dumps(doc, separators=(",", ":")).encode(), mtime=0)
    digest = sha256(blob).hexdigest()
    path.write_bytes(blob)
    replayed = subprocess.run(
        [sys.executable, "-I", CHECKER, models_path, path, digest, "--checkpoint"],
        capture_output=True, text=True, timeout=8, check=False,
    )
    if expected == "accepted":
        assert replayed.returncode == 0, replayed.stderr
        out = json.loads(replayed.stdout)
        assert out["verified_checkpoint"] is True and out["tree_sha256"] == digest
        assert (out["sep_nodes"], out["leaves"], out["open_nodes"]) == (27, 12, 16)
        print(replayed.stdout.strip())
    else:
        assert replayed.returncode and "leaf is not a Farkas contradiction" in replayed.stderr
        print(f"Required equality row omitted: checker rejected SHA-256 {digest}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    parser.add_argument("--scratch", type=Path, required=True)
    args = parser.parse_args()
    print(f"Model SHA-256 {MODELS_SHA}.")
    models = read_wide_models(args.models)
    print("The required terminal rows occur in all 244 wide models.")
    clusters = check_clusters()
    with TemporaryDirectory(dir=args.scratch) as work:
        target = Path(work) / "wide-control.json.gz"
        for duty in ("W039-low45", "W039-high6"):
            row = models[duty]["rows"].index([list(UNIT_UPPER), 1])
            prefix = (1, -1, 1, 1, 1, 1)
            tree = receipt_tree(prefix, clusters, row)
            verify_slabs(tree, prefix, clusters)
            doc = {"models_sha256": MODELS_SHA, "duty": duty, "tree": tree,
                   "checkpoint_version": 1, "search_rule": "sep"}
            replay(args.models, target, doc, "accepted")
            first_conflict(tree).pop()
            replay(args.models, target, doc, "rejected")


if __name__ == "__main__":
    main()
