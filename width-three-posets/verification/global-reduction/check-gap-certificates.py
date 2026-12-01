#!/usr/bin/env python3
"""Validate gap certificates by enumerating and grouping full linear extensions."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

from independent import check_order, decode, extensions
from posets import canonical


def digest(data):
    return sha256(data).hexdigest()


def transpose(relation):
    return [
        sum(1 << j for j in range(len(relation)) if relation[i][j])
        for i in range(len(relation))
    ]


def verify(down, dual, witness):
    n, lt = decode(dual)
    le = check_order(n, lt)
    _, primal = decode(down)
    assert canonical(transpose(primal)) == tuple(dual)
    a, b = witness["a"], witness["b"]
    aux = witness["aux"]
    excluded = {a, b, *aux}
    assert len(excluded) == len(aux) + 2 and excluded <= set(range(n))
    assert not le(a, b) and not le(b, a)
    assert all(not lt[z][a] or lt[z][b] for z in range(n))
    branch = [z for z in range(n) if le(b, z) and not lt[a][z]]
    assert all(le(x, y) or le(y, x) for x, y in combinations(branch, 2))
    margins = Counter()
    for order in extensions(n, lt):
        key = tuple(z for z in order if z not in excluded)
        margins[key] += -1 if order.index(a) < order.index(b) else 2
    assert len(margins) == witness["blocks"]
    assert min(margins.values()) == witness["min_margin"] >= 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", type=Path)
    args = parser.parse_args()
    data = args.certificates.read_bytes()
    print(f"{digest(data)}  {args.certificates.name}")
    certificates = json.loads(data)
    for n in (10, 11):
        name = f"codex-census-{n}-failures.json"
        data = Path(__file__).with_name(name).read_bytes().replace(b"\r\n", b"\n")
        print(f"{digest(data)}  {name} (LF)")
        counts = Counter()
        for row, witness in zip(json.loads(data), certificates[str(n)], strict=True):
            assert witness is not None, (n, row["down"])
            verify(row["down"], row["dual"], witness)
            counts[str(len(witness["aux"]))] += 1
        print(f"n={n}: independently verified {sum(counts.values())} certificates "
              f"{json.dumps(dict(counts), sort_keys=True)}")


if __name__ == "__main__":
    main()
