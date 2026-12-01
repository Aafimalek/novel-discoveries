#!/usr/bin/env python3
"""Exhaust the original separation forms and check mixed-tree wide folding."""
import argparse
from collections import defaultdict
from copy import deepcopy
from fractions import Fraction as F
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

from check_sep_bb import MODELS_SHA, verify
from wide_fold import FORBIDDEN, forms, inequality, supported
from wide_projection import WideProjection, expand, project_row

HERE = Path(__file__).resolve().parent


def audit_intervals():
    intervals = defaultdict(set)
    automatic = total = 0
    for c in product((-1, 0, 1), repeat=9):
        if next((a for a in c if a), 0) <= 0:
            continue
        total += 1
        form = (*c[:7], c[7] + c[8])
        shift = c[8]
        leading = next((a for a in form if a), 0)
        if leading == 0:
            assert abs(shift) == 1
            automatic += 1
            continue
        if leading < 0:
            form = tuple(-a for a in form)
            shift = -shift
        intervals[form].add((-1 - shift, 1 - shift))
    assert (total, automatic, len(intervals)) == (9841, 1, 5467)
    assert intervals.keys() == set(forms())
    for form, members in intervals.items():
        ordered = sorted(members)
        lo, hi = ordered[0]
        for a, b in ordered[1:]:
            assert a < hi
            hi = max(hi, b)
        assert (lo, hi) == FORBIDDEN[form[-1]]
        assert inequality(form, -1) == ([*form, 0], lo)
        assert inequality(form, 1) == ([-a for a in form] + [0], -hi)
        for t in (lo - F(1, 4), lo, lo + F(1, 4), F(lo + hi, 2), hi - F(1, 4), hi, hi + F(1, 4)):
            assert (lo < t < hi) == any(a < t < b for a, b in members)
    print(f"Exact original forms {total}; automatic {automatic}; grouped intervals {len(intervals)}.")


def audit_projection(models):
    wide = [m for m in models if m["branch"] in ("low45", "high6")]
    assert len(wide) == 244 and sum(supported(m) for m in models) == 244
    assert all(supported(m) for m in wide)
    z = tuple(F(i ** 2 - 7, 13) for i in range(8))
    x = expand(z)
    count = 0
    for model in wide:
        rows = model["rows"]
        projection = WideProjection(rows)
        for row in rows:
            a, b = row
            pa, pb = project_row(row)
            assert sum(ai * v for ai, v in zip(a, x, strict=True)) - b == (
                sum(ai * v for ai, v in zip(pa, z, strict=True)) - pb)
            count += 1
        for sign in (1, -1):
            bad = ([0] * 7 + [-sign, sign], sign - 1)
            lifted = projection.lift([*rows, bad], {len(rows): F(1)})
            assert all(y > 0 for y in lifted.values()) and len(lifted) == 2
            totals = [F(0)] * 9
            bound = F(0)
            for j, y in lifted.items():
                a, b = ([*rows, bad])[j]
                totals = [t + y * v for t, v in zip(totals, a, strict=True)]
                bound += y * b
            assert not any(totals) and bound == -1
    print(f"Exact equality rows in all {len(wide)} wide models; checked {count} row substitutions.")
    print("Both lift signs independently summed to zero coefficients and RHS -1 in every model.")


def all_nodes(root):
    stack = [root]
    while stack:
        node = stack.pop()
        yield node
        if "pos" in node:
            stack.extend((node["pos"], node["neg"]))


def audit_mixed(models, scratch):
    scratch.mkdir()
    script = HERE / "sep_bb_fast.py"
    cert = scratch / "certificate.json.gz"
    producer = [sys.executable, "-B", str(script), str(models), "W039-low45", str(cert)]

    def run(*args):
        result = subprocess.run([*producer, *map(str, args)], check=True, timeout=12,
                                text=True, stdout=subprocess.PIPE)
        print(result.stdout.strip())
        return json.loads(result.stdout)

    first = scratch / "legacy.json.gz"
    mixed = scratch / "mixed.json.gz"
    a = run("--limit", 9, "--checkpoint", first)
    b = run("--wide-fold", "--limit", 1024, "--resume", first, "--checkpoint", mixed)
    _, prior = verify(models, first, a["checkpoint_sha256"], checkpoint=True)
    doc, audit = verify(models, mixed, b["checkpoint_sha256"], checkpoint=True)
    assert b["lp_dimension"] == 8 and b["candidate_forms"] == 5467
    assert b["prior_checked_leaves"] == prior["leaves"]
    assert audit["leaves"] == prior["leaves"] + b["leaves"] and audit["open_nodes"]
    nodes = list(all_nodes(doc["tree"]))
    assert any("sep" in n for n in nodes) and any("wide_fold" in n for n in nodes)
    print(f"Mixed tree replay: {audit['leaves']} exact leaves, {audit['open_nodes']} open nodes.")
    invalid = deepcopy(doc)
    leaf_key = next(key for n in all_nodes(invalid["tree"]) for key, _ in n.get("farkas", [])
                    if key[0] == "wide_fold")
    leaf_key[2] *= -1
    tampered = scratch / "wrong-sign.json.gz"
    tampered.write_bytes(gzip.compress(json.dumps(invalid).encode(), mtime=0))
    try:
        verify(models, tampered, checkpoint=True)
    except ValueError as error:
        assert "not on path" in str(error)
        print("Wrong wide-fold path sign rejected.")
    else:
        raise AssertionError("tampered wide fold accepted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    parser.add_argument("--scratch", type=Path)
    args = parser.parse_args()
    blob = args.models.read_bytes()
    assert sha256(blob).hexdigest() == MODELS_SHA
    audit_intervals()
    audit_projection(json.loads(blob)["duties"])
    if args.scratch is not None:
        audit_mixed(args.models, args.scratch)


if __name__ == "__main__":
    main()
