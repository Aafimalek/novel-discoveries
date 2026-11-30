#!/usr/bin/env python3
"""Cross-check census-dual.py against the independent checker (independent.py).

For every width<=3 non-chain poset with at most NMAX elements, and for its
order dual, compare
  * census-dual.certified_pair (ideal DP counts, chain shortcut, fork cuts only)
  * independent.analyse        (all linear extensions enumerated, every cut checked
                                literally against the Lean definitions).
The two programs share no code.  Also checks that every primal failure listed
in a census-dual log (JSON lines with a "down" key) is confirmed by
independent.py, together with its dual's certified pair.

Usage: python crosscheck-dual.py NMAX [CENSUS_LOG]
"""
import importlib.util
import json
import sys
from pathlib import Path

import independent as ind
from posets import generate, ups
from census import is_chain

spec = importlib.util.spec_from_file_location(
    "census_dual", Path(__file__).resolve().parent / "census-dual.py")
cd = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cd)


def main():
    nmax = int(sys.argv[1])
    for n, posets in generate(nmax):
        checked = disagree = 0
        for P in posets:
            if is_chain(P):
                continue
            for Q in (P, tuple(ups(P))):
                a = cd.certified_pair(Q)[0] is not None
                b = ind.analyse(list(Q))["some_certified_pair"]
                checked += 1
                if a != b:
                    disagree += 1
                    print("DISAGREE", list(Q), a, b, flush=True)
        print(json.dumps({"n": n, "posets_and_duals_checked": checked, "disagreements": disagree}),
              flush=True)
        assert disagree == 0
    if len(sys.argv) > 2:
        confirmed = 0
        for line in open(sys.argv[2]):
            r = json.loads(line)
            if "down" not in r:
                continue
            p = ind.analyse(r["down"])
            d = ind.analyse(r["dual"])
            assert not p["some_certified_pair"] and p["balanced_pairs"], r["down"]
            assert d["some_certified_pair"] == (r["dual_witness"] is not None), r["dual"]
            confirmed += 1
            print(json.dumps({"down": r["down"], "independent_primal_certified": False,
                              "independent_dual_certified": d["some_certified_pair"],
                              "balanced_pairs": len(p["balanced_pairs"])}), flush=True)
        print(json.dumps({"failures_confirmed_independently": confirmed}))
    print("OK")


if __name__ == "__main__":
    main()
