#!/usr/bin/env python3
"""Exact finite cross-check of the Hall rectangle tests and weighted peeling."""
from itertools import combinations, permutations

K = 5
P = range(K)
ALL = frozenset((i, j) for i in P for j in P)

def extend(forbidden):
    return next((p for p in permutations(P) if all((i, p[i]) not in forbidden for i in P)), None)

def rectangle(forbidden):
    return next(((r, c) for a in range(1, K + 1) for r in combinations(P, a)
                 for c in combinations(P, K + 1 - a)
                 if all((i, j) in forbidden for i in r for j in c)), None)

def peel(n, cross):
    remaining, order = set(range(n)), []
    while remaining:
        degree = dict.fromkeys(remaining, 0)
        for u, v in cross:
            assert 0 <= u < n and 0 <= v < n and u != v
            if u in remaining and v in remaining:
                degree[u] += 1
                degree[v] += 1
        eligible = [u for u in remaining if degree[u] <= 4]
        if not eligible:
            break
        u = min(eligible)
        remaining.remove(u)
        order.append(u)
    return order, sorted(remaining)

# Symmetric up to row and column permutation: exhaust the 4x4 used palette.
used = sorted(p for p in ALL if max(p) < 4)
checked = 0
for k in range(8):
    for pairs in combinations(used, k):
        f = frozenset(pairs)
        assert extend(f) is not None
        checked += 1
f = frozenset((i, j) for i in (0, 1) for j in range(4))
assert extend(f) is None and rectangle(f) == ((0, 1), (0, 1, 2, 3))
assert peel(3, [(0, 1)] * 2 + [(1, 2)] * 2) == ([0, 1, 2], [])
assert peel(2, [(0, 1)] * 5) == ([], [0, 1])
print(f"{checked} forbidden-pair patterns on two four-color palettes, of size at most seven, extend.")
print("Eight-pair fixed-palette obstruction and weighted peeling examples verified.")
