#!/usr/bin/env python3
"""Save exact folded branches forced by at most two source or path rows."""
import argparse
from collections import defaultdict, deque
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from math import gcd
from pathlib import Path

from check_sep_bb import CHECKPOINT_VERSION, MODELS_SHA
from close_fold import THRESHOLD, forms, inequality, supported
from close_projection import CloseProjection, project_row


def folded_sides():
    sides = defaultdict(list)
    for form in forms():
        scale = gcd(*form)
        for sign in (1, -1):
            primitive = tuple(sign * a // scale for a in form)
            sides[primitive].append((form, sign, scale, THRESHOLD[abs(form[-1])]))
    return sides


def leaf(rows, keys, projection, witnesses):
    weights = defaultdict(Fraction)
    for index, weight in witnesses:
        weights[index] += weight
    lifted = projection.lift(rows, weights)
    return {"farkas": [[keys[j], str(weight)] for j, weight in sorted(lifted.items())]}


def seed(base, limit):
    rows = list(base)
    keys = [["src", i] for i in range(len(rows))]
    project = CloseProjection(rows)
    sides = folded_sides()
    retained = {}
    projected = []
    pending = deque()
    root = {"open": True}
    cursor = root
    counts = {"one_row": 0, "two_rows": 0}

    def propose(a, b, witness):
        scale = gcd(*a)
        if scale == 0:
            if b < 0:
                pending.append((None, 0, Fraction(0), witness))
            return
        primitive = tuple(q // scale for q in a)
        for form, sign, fold_scale, threshold in sides.get(primitive, ()):
            if b * fold_scale < scale * threshold:
                pending.append((form, sign, Fraction(scale, fold_scale), witness))

    def offer(index, row):
        a, b = project_row(row)
        propose(a, b, (index,))
        for j, (w, rhs) in enumerate(projected):
            propose(tuple(x + y for x, y in zip(a, w, strict=True)), b + rhs, (j, index))
        projected.append((a, b))

    for index, row in enumerate(rows):
        offer(index, row)
    splits = 0
    while pending and splits < limit:
        form, sign, multiplier, witness = pending.popleft()
        witnesses = [(index, Fraction(1)) for index in witness]
        if form is None:
            cursor.clear()
            cursor.update(leaf(rows, keys, project, witnesses))
            return root, splits, counts, True
        if form in retained:
            chosen, index = retained[form]
            if chosen == sign:
                witnesses.append((index, multiplier))
                cursor.clear()
                cursor.update(leaf(rows, keys, project, witnesses))
                return root, splits, counts, True
            continue

        excluded = "pos" if sign == 1 else "neg"
        following = "neg" if sign == 1 else "pos"
        failed_index = len(rows)
        rejected_row = inequality(form, sign)
        rejected_key = ["fold", list(form), sign]
        witnesses.append((failed_index, multiplier))
        contradiction = leaf([*rows, rejected_row], [*keys, rejected_key], project, witnesses)
        next_row = inequality(form, -sign)
        next_key = ["fold", list(form), -sign]
        cursor.clear()
        cursor.update({"fold": list(form), excluded: contradiction, following: {"open": True}})
        cursor = cursor[following]
        retained[form] = (-sign, len(rows))
        rows.append(next_row)
        keys.append(next_key)
        offer(len(rows) - 1, next_row)
        splits += 1
        counts["one_row" if len(witness) == 1 else "two_rows"] += 1
    return root, splits, counts, False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    parser.add_argument("duty")
    parser.add_argument("output", type=Path)
    parser.add_argument("--limit", type=int, default=128)
    args = parser.parse_args()
    if not 1 <= args.limit <= 256:
        parser.error("--limit must be between 1 and 256")
    data = args.models.read_bytes()
    if sha256(data).hexdigest() != MODELS_SHA:
        parser.error("models hash mismatch")
    model = next((m for m in json.loads(data)["duties"] if m["id"] == args.duty), None)
    if model is None or not supported(model):
        parser.error("a close duty with the checked equalities is required")
    tree, splits, counts, closed = seed(model["rows"], args.limit)
    header = {"models_sha256": MODELS_SHA, "duty": args.duty, "tree": tree}
    if not closed:
        header.update({"checkpoint_version": CHECKPOINT_VERSION, "search_rule": "fold"})
    compressed = gzip.compress(json.dumps(header, separators=(",", ":")).encode(), mtime=0)
    with args.output.open("xb") as out:
        out.write(compressed)
    print(json.dumps({"duty": args.duty, "closed": closed, "forced_signs": splits,
                      **counts, "sha256": sha256(compressed).hexdigest()}))


if __name__ == "__main__":
    main()
