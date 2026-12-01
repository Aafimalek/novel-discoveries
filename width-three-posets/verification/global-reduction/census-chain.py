#!/usr/bin/env python3
"""Exhaustive census of the CHAIN-PAIR statement over all width<=3 posets that
are not chains, with NMIN..NMAX elements (primal only):

  some good pair (a, b)  [a, b incomparable, every z < a has z < b]
  with 3 c(b) <= 2 t     [c(b) = #linear extensions with a before b]
  has a chain branch     [{z : b <= z, not a < z} totally ordered].

By the kernel-checked exists_balanced_of_chain_branch such a pair yields a
balanced pair.  Exact integers; single-threaded.

Per n: number of posets, number with a chain pair, the minimum number of chain
pairs of a poset (with one poset attaining it), and the posets without one.

Usage: python census-chain.py NMAX [NMIN]
"""
import json
import sys
import time

from posets import generate
from hypotheses import extension_counts
from census import is_chain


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
            S = [z for z in range(n)
                 if (z == b or (down[z] >> b) & 1) and not (down[z] >> a) & 1]
            if all(x == y or (down[x] >> y) & 1 or (down[y] >> x) & 1 for x in S for y in S):
                out.append((a, b, N[a][b]))
    return out, t


def main():
    nmax = int(sys.argv[1])
    nmin = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    t0 = time.time()
    for n, posets in generate(nmax):
        if n < nmin:
            print(json.dumps({"n": n, "generated": len(posets),
                              "seconds": round(time.time() - t0, 1)}), flush=True)
            continue
        st = {"posets": 0, "with_chain_pair": 0}
        fails = []
        fewest = None
        for P in posets:
            if is_chain(P):
                continue
            st["posets"] += 1
            pairs, t = chain_pairs(P)
            if pairs:
                st["with_chain_pair"] += 1
                if fewest is None or len(pairs) < fewest[0]:
                    fewest = (len(pairs), list(P), t, [list(p) for p in pairs])
            elif len(fails) < 1000:
                fails.append({"down": list(P), "t": t})
        print(json.dumps({"n": n, **st, "fewest_chain_pairs": fewest,
                          "without_chain_pair": fails,
                          "seconds": round(time.time() - t0, 1)}), flush=True)


if __name__ == "__main__":
    main()
