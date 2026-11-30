#!/usr/bin/env python3
"""Stage an ES33 two-insertion slice with unchanged signs on 31 fixed points."""
import argparse
import csv
import hashlib
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "extension32"))
from extension32 import determinant
from signotope_cnf import COMPACT

WITNESS_SHA = "f72c754dbfddf61cf8382ba00a2652a82bcb083b4d75fc56b2ef0bf361c124f3"


def specialize(ids, clause):
    output = []
    for literal in clause:
        value = ids[abs(literal) - 1]
        if isinstance(value, bool):
            if value == (literal > 0):
                return None
        else:
            output.append(value if literal > 0 else -value)
    return output


def stage(witness, removed, insertions, dest):
    data = witness.read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(data).hexdigest() != WITNESS_SHA:
        raise ValueError("unexpected witness bytes")
    points = [(int(row["x"]), int(row["y"]))
              for row in csv.DictReader(data.decode("ascii").splitlines())]
    if len(points) != 32 or any(a[0] >= b[0] for a, b in zip(points, points[1:])):
        raise ValueError("bad fixed point order")
    if not 0 <= removed < 32 or not 0 <= insertions[0] < insertions[1] < 33:
        raise ValueError("bad deletion or insertion positions")
    unknown = set(insertions)
    fixed = [i for i in range(33) if i not in unknown]
    positions = dict(zip(fixed, (p for i, p in enumerate(points) if i != removed), strict=True))

    variable = 0
    signs = {}
    for row in combinations(range(33), 3):
        if unknown.intersection(row):
            variable += 1
            signs[row] = variable
        else:
            d = determinant(*(positions[i] for i in row))
            if d == 0:
                raise ValueError("old collinear triple")
            signs[row] = d > 0
    sign_count = variable
    parity = {}
    clauses = []
    for row in combinations(range(33), 4):
        triple_values = [signs[t] for t in combinations(row, 3)]
        if unknown.intersection(row):
            variable += 1
            parity[row] = variable
            for clause in COMPACT:
                mapped = specialize([*triple_values, variable], clause)
                if mapped is not None:
                    clauses.append(mapped)
        else:
            parity[row] = bool(sum(triple_values) % 2)
    local_count = len(clauses)
    fixed_counts = [0] * 8

    def visit(old, first):
        fixed_counts[len(old)] += 1
        if len(old) == 7:
            raise ValueError("retained points already have a convex heptagon")
        if len(old) in (5, 6):
            for new in combinations(insertions, 7 - len(old)):
                whole = tuple(sorted((*old, *new)))
                clauses.append([parity[q] for q in combinations(whole, 4) if not unknown.isdisjoint(q)])
        triples = list(combinations(old, 3))
        for index in range(first, len(fixed)):
            next_point = fixed[index]
            if all(not parity[t + (next_point,)] for t in triples):
                visit(old + (next_point,), index + 1)

    visit((), 0)
    with dest.open("w", encoding="ascii", newline="\n") as out:
        print(f"p cnf {variable} {len(clauses)}", file=out)
        out.writelines(" ".join(map(str, (*row, 0))) + "\n" for row in clauses)
    print(f"Removed original point {removed}; insert at final sorted positions {insertions}")
    print(f"{sign_count} new orientation variables, {variable-sign_count} new four-set bits")
    print(f"{local_count} local clauses, {fixed_counts[5]} old convex pentagons, "
          f"{fixed_counts[6]} old convex hexagons, zero old convex heptagons")
    print(f"{variable} variables and {len(clauses)} clauses")
    print(f"SHA-256 {hashlib.sha256(dest.read_bytes()).hexdigest()}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("removed", type=int)
    parser.add_argument("first", type=int)
    parser.add_argument("second", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    stage(args.witness, args.removed, (args.first, args.second), args.output)


if __name__ == "__main__":
    main()
