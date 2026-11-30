#!/usr/bin/env python3
"""Replay the seven-coordinate lift on a complete archived close-duty tree."""
import argparse
from collections import Counter
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from close_fold import TOP_EQUALITIES, supported
from close_projection import CloseProjection, expand, project_row
from coverage_ledger import audit, read_models


ARCHIVE_SHA = "f89ee2943baa56c152eac03249998915c1b1cf6f40b3fe07b1685bd7a8adf458"


def dot(a, x):
    return sum(t * v for t, v in zip(a, x, strict=True))


def check_substitution(models):
    z = tuple(Fraction(i, i + 1) for i in range(1, 8))
    x = expand(z)
    assert x[7] - x[6] == 1 == x[8] - x[7]
    total = 0
    for model in models.values():
        if not supported(model):
            continue
        for a, b in model["rows"]:
            p, q = project_row((a, b))
            assert dot(a, x) - b == dot(p, z) - q
            total += 1
    print(f"Exact affine substitution checked on {total} rows of the pinned close models.")


def relift(tree, source):
    lift = CloseProjection(source)
    equalities = {i for i, (a, b) in enumerate(source) if (tuple(a), b) in TOP_EQUALITIES}
    source_keys = [["src", i] for i in range(len(source))]
    counters = Counter()
    tamper = None

    def walk(node, rows, keys):
        nonlocal tamper
        if "farkas" not in node:
            form = node["sep"]
            for name, sign in (("neg", -1), ("pos", 1)):
                walk(node[name], [*rows, ([-sign * c for c in form], -1)],
                     [*keys, ["sep", form, sign]])
            return
        projected = {}
        for key, multiplier in node["farkas"]:
            idx = keys.index(key)
            if idx not in equalities:
                projected[idx] = Fraction(multiplier)
        y = lift.lift(rows, projected)
        corrections = set(y) - set(projected)
        assert corrections <= equalities and len(corrections) <= 2
        counters.update(corrections)
        node["farkas"] = [[keys[i], str(v)] for i, v in sorted(y.items())]
        if tamper is None and corrections:
            tamper = node["farkas"], keys[min(corrections)]

    walk(tree, source, source_keys)
    assert set(counters) == set().union(*lift.equality_indices)
    assert tamper is not None
    print(f"Applied both signs of each equality to {sum(counters.values())} row corrections.")
    return tamper


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    parser.add_argument("--scratch", type=Path, required=True)
    args = parser.parse_args()
    models = read_models(args.models)
    check_substitution(models)

    archive = Path(__file__).resolve().with_name("certs") / "C003.json.gz"
    blob = archive.read_bytes()
    assert sha256(blob).hexdigest() == ARCHIVE_SHA
    cert = json.loads(gzip.decompress(blob))
    rows = models[cert["duty"]]["rows"]
    for deleted, (a, b) in enumerate(rows):
        if (tuple(a), b) in TOP_EQUALITIES:
            try:
                CloseProjection(rows[:deleted] + rows[deleted + 1:])
            except ValueError:
                break
    else:
        raise AssertionError("missing equality was accepted")
    leaf, dropped_key = relift(cert["tree"], rows)
    with TemporaryDirectory(dir=args.scratch) as work:
        target = Path(work) / "control.json.gz"
        for expected in ("verified", "rejected"):
            blob = gzip.compress(json.dumps(cert, separators=(",", ":")).encode(), mtime=0)
            digest = sha256(blob).hexdigest()
            target.write_bytes(blob)
            record = audit(args.models, models, target, digest, 15)
            assert record["status"] == expected, record
            if expected == "verified":
                assert record["leaves"] == 1771
                print(f"Independent nine-coordinate replay accepted {record['leaves']} lifted leaves.")
                print(f"Lifted control SHA-256 {digest}.")
                leaf[:] = [item for item in leaf if item[0] != dropped_key]
            else:
                print("Independent checker rejected the lifted tree with an equality row removed.")


if __name__ == "__main__":
    main()
