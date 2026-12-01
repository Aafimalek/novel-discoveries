#!/usr/bin/env python3
"""Census of the two global statements of GlobalReduction.lean, primal only:

  GlobalCertificateReduction : some good pair (a, b) with 3 c(b) <= 2 t has a
                               Lean CutCertificate at every proper branch ideal;
  GlobalTwinReduction        : the same with (a, b) restricted to downset twins
                               (z < a <-> z < b).

Also records how often the twin case is settled by the chain-branch theorem
alone (some twin orientation (a, b) has a chain branch and 3 c(b) <= 2 t).

Usage: python census2.py NMAX [NMIN]
"""
import json
import sys
import time

from posets import generate, ups
from hypotheses import extension_counts, pair_report, Branch
from census import is_chain


def is_chain_set(down, S):
    return all(x == y or (down[x] >> y) & 1 or (down[y] >> x) & 1 for x in S for y in S)


def main():
    nmax = int(sys.argv[1])
    nmin = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    t0 = time.time()
    for n, posets in generate(nmax):
        if n < nmin:
            continue
        st = {"posets": 0, "global": 0, "twin": 0, "twin_chain": 0}
        fails = []
        for P in posets:
            if is_chain(P):
                continue
            st["posets"] += 1
            up = ups(P)
            t, N = extension_counts(P)
            glob = twin = False
            pairs = [(a, b) for a in range(n) for b in range(n)
                     if a != b and not (P[a] >> b & 1) and not (P[b] >> a & 1)
                     and not (P[a] & ~P[b]) and 3 * N[a][b] <= 2 * t]
            twin_chain = any(P[a] == P[b] and is_chain_set(P, Branch(P, up, a, b).S)
                             for a, b in pairs)
            # twins first: they settle both questions at once when they pass
            pairs.sort(key=lambda p: P[p[0]] != P[p[1]])
            for a, b in pairs:
                is_twin = P[a] == P[b]
                if glob and (twin or not is_twin):
                    continue
                rep = pair_report(P, up, t, N, a, b)
                if rep["certificates"]:
                    glob = True
                    twin |= is_twin
                if glob and twin:
                    break
            st["global"] += glob
            st["twin"] += twin
            st["twin_chain"] += twin_chain
            if not (glob and twin) and len(fails) < 5:
                fails.append({"down": list(P), "global": glob, "twin": twin})
        print(json.dumps({"n": n, **st, "fail_examples": fails,
                          "seconds": round(time.time() - t0, 1)}), flush=True)


if __name__ == "__main__":
    main()
