#!/usr/bin/env python3
"""Fork census.  For every good pair (a, b) (incomparable, z<a -> z<b; no
probability condition) of every width<=3 poset with at most NMAX elements and
of its dual, classify the branch S:

  nofork   : S \\ {b} is empty or has a minimum (so the cut {b} is certified);
  fork     : S \\ {b} has two minimal labels (the cut {b} is never certified:
             no single head has gate <= 2, and a weighted certificate needs two
             anchors with positive total deficit, impossible in D = {b}).

and record whether every proper ideal containing b has a Lean CutCertificate.
Claim checked: every nofork pair is fully certified.

Also records, per poset, whether some good pair with 3c(b) <= 2t is nofork.

Usage: python fork-census.py NMAX
"""
import json
import sys
import time

from posets import generate, ups
from hypotheses import extension_counts, pair_report
from census import is_chain


def fork(down, S, b):
    rest = [z for z in S if z != b]
    if not rest:
        return False
    return not any(all(w == z or (down[w] >> z) & 1 for w in rest) for z in rest)


def main():
    nmax = int(sys.argv[1])
    t0 = time.time()
    for n, posets in generate(nmax):
        st = {"pairs_nofork": 0, "pairs_nofork_certified": 0, "pairs_fork": 0,
              "pairs_fork_certified": 0, "posets": 0, "posets_with_weak_nofork_pair": 0,
              "posets_with_weak_certified_pair": 0}
        bad = []
        for P in posets:
            if is_chain(P):
                continue
            st["posets"] += 1
            weak_nofork = weak_cert = False
            for down in (P, tuple(ups(P))):
                up = ups(down)
                t, N = extension_counts(down)
                for a in range(n):
                    for b in range(n):
                        if a == b or down[a] >> b & 1 or down[b] >> a & 1 or down[a] & ~down[b]:
                            continue
                        rep = pair_report(down, up, t, N, a, b)
                        f = fork(down, rep["branch"], b)
                        key = "pairs_fork" if f else "pairs_nofork"
                        st[key] += 1
                        if rep["certificates"]:
                            st[key + "_certified"] += 1
                        elif not f:
                            bad.append((list(down), a, b))
                        if 3 * N[a][b] <= 2 * t:
                            weak_nofork |= not f
                            weak_cert |= rep["certificates"]
            st["posets_with_weak_nofork_pair"] += weak_nofork
            st["posets_with_weak_certified_pair"] += weak_cert
        print(json.dumps({"n": n, **st, "nofork_uncertified_examples": bad[:3],
                          "seconds": round(time.time() - t0, 1)}), flush=True)


if __name__ == "__main__":
    main()
