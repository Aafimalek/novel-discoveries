#!/usr/bin/env python3
"""Hill-climb (climb.py moves) for a width-three poset with NO chain pair:
no good pair (a, b) with 3 c(b) <= 2 t whose branch {z : b <= z, not a < z}
is a chain.  Primal only: the kernel-checked exists_balanced_of_chain_branch
needs no dual.

score = sum over chain pairs of (1 + (2/3 - Pr(a<b)))   (0 = counterexample)

Usage: python climb-chain.py SEED START STEPS [--anneal T0]  (as climb.py)
"""
from fractions import Fraction

import climb
from posets import ups
from hypotheses import extension_counts


def chain_pairs(down):
    n = len(down)
    t, N = extension_counts(down)
    out = []
    for a in range(n):
        for b in range(n):
            if a == b or (down[a] >> b) & 1 or (down[b] >> a) & 1 or down[a] & ~down[b]:
                continue
            if 3 * N[a][b] > 2 * t:
                continue
            S = [z for z in range(n) if (z == b or (down[z] >> b) & 1) and not (down[z] >> a) & 1]
            if all(x == y or (down[x] >> y) & 1 or (down[y] >> x) & 1 for x in S for y in S):
                out.append((a, b, Fraction(N[a][b], t)))
    return out, t


def score(down):
    pairs, _ = chain_pairs(down)
    return sum((1 + Fraction(2, 3) - p for _, _, p in pairs), Fraction(0))


if __name__ == "__main__":
    climb.score = score
    climb.main()
