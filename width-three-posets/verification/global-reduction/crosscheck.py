#!/usr/bin/env python3
"""Cross-check independent.py against hypotheses.py on every width<=3 non-chain
poset with at most NMAX elements: t, every c(a, b), and the certificate verdict
(all proper ideals containing b certified) for every good pair.

Usage: python crosscheck.py NMAX
"""
import sys
from posets import generate, ups
from hypotheses import extension_counts, pair_report
from census import is_chain
import independent as ind

nmax = int(sys.argv[1])
pairs = posets_seen = 0
for n, posets in generate(nmax):
    for P in posets:
        if is_chain(P):
            continue
        posets_seen += 1
        up = ups(P)
        t, N = extension_counts(P)
        m, lt = ind.decode(P)
        le = ind.check_order(m, lt)
        t2, c = ind.counts(m, ind.extensions(m, lt))
        assert t == t2 and all(N[x][y] == c[x][y] for x in range(n) for y in range(n) if x != y), P
        for a in range(n):
            for b in range(n):
                if a == b or le(b, a) or lt[a][b]:
                    continue
                if not all(lt[z][b] for z in range(n) if lt[z][a]):
                    continue
                rep = pair_report(P, up, t, N, a, b)
                _, failing = ind.certified(m, lt, le, a, b)
                assert rep["certificates"] == (not failing), (P, a, b)
                pairs += 1
print(f"agree on {posets_seen} posets (n <= {nmax}), {pairs} good pairs: t, c, certificate verdicts")
