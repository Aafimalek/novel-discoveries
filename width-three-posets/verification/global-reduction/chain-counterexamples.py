#!/usr/bin/env python3
"""Exact report on the three nine-element width-three posets with no chain
pair (from census-chain-9.log): every good pair, Pr(a<b) = c(b)/t, its branch,
whether the branch is a chain, and the certificate status of every proper
branch ideal containing b (hypotheses.py, the Lean definitions).  Also the dual
poset's chain pairs and the poset's balanced pairs.  Exact integers.
"""
import json
from fractions import Fraction

from posets import ups, bits
from hypotheses import extension_counts, Branch, certificate
import importlib.util
spec = importlib.util.spec_from_file_location("cc", "census-chain.py")
cc = importlib.util.module_from_spec(spec); spec.loader.exec_module(cc)

EXAMPLES = [(0, 0, 1, 2, 10, 10, 43, 47, 123), (0, 0, 2, 3, 6, 6, 39, 47, 119),
            (0, 0, 2, 6, 3, 6, 39, 55, 127)]


def relations(P):
    n = len(P)
    # cover relations
    return [(i, j) for j in range(n) for i in bits(P[j])
            if not any((P[k] >> i) & 1 for k in bits(P[j]))]


for P in EXAMPLES:
    n = len(P)
    up = ups(P)
    t, N = extension_counts(P)
    print(f"== down={list(P)}  covers={relations(P)}  t={t}")
    for a in range(n):
        for b in range(n):
            if a == b or (P[a] >> b) & 1 or (P[b] >> a) & 1 or P[a] & ~P[b]:
                continue
            br = Branch(P, up, a, b)
            S = br.S
            chain = all(x == y or (P[x] >> y) & 1 or (P[y] >> x) & 1 for x in S for y in S)
            cuts = []
            for D in sorted(br.ideals()):
                if D == 0 or D == br.mask:
                    continue
                c = certificate(br, D)
                cuts.append((bits(D), c[0] if c else None))
            ok = all(c for _, c in cuts)
            print(f"  ({a},{b}) Pr(a<b)={Fraction(N[a][b], t)} weak={3*N[a][b] <= 2*t} "
                  f"S={S} chain={chain} certified={ok} "
                  f"uncertified_cuts={[d for d, c in cuts if c is None]} "
                  f"weighted_cuts={[d for d, c in cuts if c == 'weighted']}")
    bal = [(x, y, str(Fraction(N[x][y], t))) for x in range(n) for y in range(x + 1, n)
           if not (P[x] >> y) & 1 and not (P[y] >> x) & 1 and t <= 3 * N[x][y] <= 2 * t]
    print(f"  balanced pairs: {bal}")
    dp, dt = cc.chain_pairs(tuple(up))
    print(f"  dual: t={dt}, chain pairs (a,b,c(b)) = {dp}")
