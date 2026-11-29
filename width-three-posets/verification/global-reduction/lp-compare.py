#!/usr/bin/env python3
"""Compare the Lean cut certificates with the most general rank-pooling
certificate (exact LP of lpcert.py) on EVERY proper ideal containing b of the
branch of EVERY good pair (a, b) (no probability condition) of every width<=3
poset with at most NMAX elements, and of its dual.

Reports counts of cuts certified by both / Lean only / LP only / neither, and
the shapes of the uncertified cuts: whether D = {b} with S \\ {b} lacking a
minimum (the 'fork' cut).  Lean-only must be 0 (Lean certificates are special
LP certificates); an LP-only cut would show that richer weights/heads help.

Usage: python lp-compare.py NMAX
"""
import json
import sys
import time

from posets import generate, ups, bits
from hypotheses import Branch, certificate
from lpcert import lp_certificate, linear_extensions
from census import is_chain


def main():
    nmax = int(sys.argv[1])
    t0 = time.time()
    total = {"both": 0, "lean_only": 0, "lp_only": 0, "neither": 0,
             "neither_fork_at_b": 0, "neither_other": 0}
    examples = []
    for n, posets in generate(nmax):
        for P in posets:
            if is_chain(P):
                continue
            for down in (P, tuple(ups(P))):
                up = ups(down)
                for a in range(n):
                    for b in range(n):
                        if a == b or down[a] >> b & 1 or down[b] >> a & 1 or down[a] & ~down[b]:
                            continue
                        br = Branch(down, up, a, b)
                        exts = None
                        for D in br.ideals():
                            if D == 0 or D == br.mask:
                                continue
                            lean = certificate(br, D) is not None
                            if exts is None:
                                exts = linear_extensions(br.S, down)
                            lp = lp_certificate(br.S, set(bits(D)), down, exts) is not None
                            key = {(True, True): "both", (True, False): "lean_only",
                                   (False, True): "lp_only", (False, False): "neither"}[(lean, lp)]
                            total[key] += 1
                            if key == "neither":
                                rest = [z for z in br.S if z != b]
                                has_min = any(all(w == z or (down[w] >> z) & 1 for w in rest)
                                              for z in rest)
                                fork = D == (1 << b) and not has_min
                                total["neither_fork_at_b" if fork else "neither_other"] += 1
                                if not fork and len(examples) < 5:
                                    examples.append({"down": list(down), "a": a, "b": b,
                                                     "D": bits(D), "S": br.S})
                            if key in ("lean_only", "lp_only") and len(examples) < 10:
                                examples.append({"kind": key, "down": list(down), "a": a,
                                                 "b": b, "D": bits(D), "S": br.S})
        print(json.dumps({"n": n, **total, "seconds": round(time.time() - t0, 1)}), flush=True)
    print(json.dumps({"examples": examples}))


if __name__ == "__main__":
    main()
