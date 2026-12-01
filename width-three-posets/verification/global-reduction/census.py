#!/usr/bin/env python3
"""Census: which hypotheses of exists_balanced_of_cut_certificates can fail
globally, over all posets of width <= 3 that are not chains, up to n elements.

For each poset P (and separately its dual) we ask whether some ordered pair
(a, b) satisfies

    incomparable, good (z < a -> z < b), weakhalf (3 c(b) <= 2 t),
    maxima (<= 2 maximal branch labels), certificates (every proper branch ideal).

We also record the strict `half` (2 c(b) <= t) used verbatim in the Lean theorem.
Exact integer / Fraction arithmetic; single-threaded.

Usage: python census.py NMAX [--dump FILE]
"""
import json
import sys
import time

from posets import generate, ups
from hypotheses import extension_counts, has_balanced, pair_report


def is_chain(down):
    n = len(down)
    return sorted(bin(d).count("1") for d in down) == list(range(n))


def dual(down):
    return tuple(ups(down))


def analyse(down):
    """Return a dict of booleans describing the best pair status of `down`."""
    up = ups(down)
    t, N = extension_counts(down)
    n = len(down)
    flags = {"good": False, "good_weak": False, "good_half": False,
             "pass_weak": False, "pass_half": False, "maxima_fail": False}
    witness = None
    for a in range(n):
        for b in range(n):
            if a == b or (down[a] >> b) & 1 or (down[b] >> a) & 1:
                continue
            if down[a] & ~down[b]:
                continue
            flags["good"] = True
            p3 = 3 * N[a][b] <= 2 * t
            p2 = 2 * N[a][b] <= t
            if not p3:
                continue
            flags["good_weak"] = True
            flags["good_half"] |= p2
            rep = pair_report(down, up, t, N, a, b)
            if not rep["maxima"]:
                flags["maxima_fail"] = True
            if rep["maxima"] and rep["certificates"]:
                flags["pass_weak"] = True
                if p2:
                    flags["pass_half"] = True
                    witness = (a, b)
    flags["balanced"] = has_balanced(t, N, down)
    return flags, witness


def main():
    nmax = int(sys.argv[1])
    dump = sys.argv[sys.argv.index("--dump") + 1] if "--dump" in sys.argv else None
    failures = []
    t0 = time.time()
    for n, posets in generate(nmax):
        stats = {}
        for P in posets:
            if is_chain(P):
                continue
            f, _ = analyse(P)
            g, _ = analyse(dual(P))
            assert f["good"] and g["good"], P          # a good pair always exists
            assert f["balanced"], P                    # small posets: sanity
            key = (f["good_weak"], f["good_half"], f["pass_weak"], f["pass_half"],
                   g["pass_weak"], g["pass_half"], f["maxima_fail"] or g["maxima_fail"])
            stats[key] = stats.get(key, 0) + 1
            if not (f["pass_half"] or g["pass_half"]):
                failures.append({"n": n, "down": list(P),
                                 "primal": f, "dual": g})
        total = sum(stats.values())
        def count(pred):
            return sum(v for k, v in stats.items() if pred(*k))
        print(json.dumps({
            "n": n, "nonchain_posets": total,
            "no_good_pair_with_weakhalf": count(lambda gw, gh, pw, ph, dpw, dph, mf: not gw),
            "no_good_pair_with_half": count(lambda gw, gh, pw, ph, dpw, dph, mf: not gh),
            "maxima_ever_fails": count(lambda *k: k[6]),
            "primal_pass_half": count(lambda gw, gh, pw, ph, dpw, dph, mf: ph),
            "primal_pass_weakhalf": count(lambda gw, gh, pw, ph, dpw, dph, mf: pw),
            "primal_or_dual_pass_half": count(lambda gw, gh, pw, ph, dpw, dph, mf: ph or dph),
            "primal_or_dual_pass_weakhalf": count(lambda gw, gh, pw, ph, dpw, dph, mf: pw or dpw),
            "seconds": round(time.time() - t0, 1)}), flush=True)
    if dump:
        with open(dump, "w") as fh:
            json.dump(failures, fh)


if __name__ == "__main__":
    main()
