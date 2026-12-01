#!/usr/bin/env python3
"""strengthen.py IN.cnf OUT.cnf [--blocks extra]
Append Lean-justified rows to a size-17 family formula (same numbering as the archived
order-17 encoders: pairs 1297..1512, degree thresholds 9719..9886).

extra: `extraDegreeRows` of DegOneCNF -- for every ordered group pair (g,h) with h not g and
not the archived degree partner of g, every label a, every adjacency pattern t of (g,a)
towards h and every d = 1..6:  pattern t  ->  (freq(g,a) >= d  iff  d <= popcount t).
"""
import sys
from itertools import combinations, product
CP = list(combinations(range(4), 2))
def pNum(i, j, a, b):
    if i > j: i, j, a, b = j, i, b, a
    return 1297 + 36 * CP.index((i, j)) + 6 * a + b
def dNum(g, a, d): return 9719 + 7 * (6 * g + a) + d
EXTRA = [(0, 2), (0, 3), (1, 2), (1, 3), (2, 1), (2, 3), (3, 1), (3, 2)]
def extra_row(k, a, t, d):
    g, h = EXTRA[k]
    pat = [(t >> (5 - j)) & 1 for j in range(6)]
    return ([(-1 if z else 1) * pNum(g, h, a, j) for j, z in enumerate(pat)]
            + [(1 if d <= sum(pat) else -1) * dNum(g, a, d)])
def extra_rows():
    return [extra_row(k, a, t, d) for k, a, t, d in product(range(8), range(6), range(64), range(1, 7))]
def main():
    inp, out = sys.argv[1:3]
    rows = [l.strip() for l in open(inp) if l.strip() and l[0] not in "cp"]
    nv = int(open(inp).readline().split()[2])
    add = [" ".join(map(str, r)) + " 0" for r in extra_rows()]
    with open(out, "w", newline="\n") as f:
        f.write(f"p cnf {nv} {len(rows) + len(add)}\n")
        for r in rows + add: f.write(r + "\n")
    print(out, len(rows), "+", len(add))
main()
