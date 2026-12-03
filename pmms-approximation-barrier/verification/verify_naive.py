#!/usr/bin/env python3
"""Checker 1 (definition level, exact arithmetic).

Reads an additive instance (one line of integer values per agent) and computes

    alpha* = max over allocations X of  min over ordered pairs i != j of
             v_i(X_i) / mu_i(X_i u X_j),

where mu_i(S) = max over splits S = T u (S \\ T) of min(v_i(T), v_i(S \\ T)) is agent i's
two-agent maximin share of S.  Pairs with mu_i(S) = 0 impose no constraint.

Every allocation (n^m of them) and every split of every pooled set is enumerated directly.
No pruning, no floating point.  An alpha-PMMS allocation exists iff alpha <= alpha*.

Usage: python3 verify_naive.py instance.txt
"""
import sys
from fractions import Fraction
from itertools import product


def read_instance(path):
    rows = [list(map(int, line.split())) for line in open(path) if line.strip()]
    m = len(rows[0])
    assert all(len(r) == m for r in rows), "ragged instance"
    assert all(x >= 0 for r in rows for x in r), "values must be non-negative"
    return rows


def two_agent_mms(vals, items):
    """max over all 2-splits of `items` of the smaller part's value (direct enumeration)."""
    best = 0
    for side in product((0, 1), repeat=len(items)):
        a = sum(vals[g] for g, s in zip(items, side) if s == 0)
        b = sum(vals[g] for g, s in zip(items, side) if s == 1)
        best = max(best, min(a, b))
    return best


def alpha_of(values, alloc):
    n, m = len(values), len(alloc)
    bundles = [[g for g in range(m) if alloc[g] == i] for i in range(n)]
    worst = None
    for i in range(n):
        own = sum(values[i][g] for g in bundles[i])
        for j in range(n):
            if j == i:
                continue
            mu = two_agent_mms(values[i], bundles[i] + bundles[j])
            if mu == 0:
                continue
            r = Fraction(own, mu)
            if worst is None or r < worst:
                worst = r
    return worst  # None means no constraint at all (cannot happen for the instance here)


def main():
    values = read_instance(sys.argv[1])
    n, m = len(values), len(values[0])
    best, arg, count = None, None, 0
    for alloc in product(range(n), repeat=m):
        count += 1
        a = alpha_of(values, alloc)
        if a is None:
            print("allocation with no PMMS constraint:", alloc)
            return
        if best is None or a > best:
            best, arg = a, alloc
    print(f"agents={n} goods={m} allocations checked={count}")
    print(f"max over allocations of min pairwise ratio = {best} (= {float(best):.9f})")
    print(f"attained by allocation (good -> agent): {arg}")
    print("PMMS allocation exists" if best >= 1 else "no PMMS allocation exists")
    print(f"best < 78/79: {best < Fraction(78, 79)}")


if __name__ == "__main__":
    main()
