#!/usr/bin/env python3
"""Fork cuts above the bottom: the symbolic single-certificate condition, checked exhaustively.

For a branch S of a good pair (a, b), a proper ideal D of S containing b, and a
label x in S \\ D, let

    og(x, D) = #{z in S \\ D : not x < z}      (outsideGate in ForkCuts.lean).

ForkCuts.lean proves (kernel-checked):
  * SingleCertificate at D  =>  og(x, D) <= |L(u)| for some x outside, u in D;
  * if D has a top element: SingleCertificate at D  <=>  og(x, D) <= |D| for some x.
In width three S \\ D has <= 2 maximal labels u1, u2 in D covering D, and the
best single credit is c(D) = max(min(l1, l2), 2 max(l1, l2) - |D|) with
l_i = |L(u_i)|; hence SingleCertificate <=> min_x og(x, D) <= c(D).  For a fork
cut the best x is a minimal outside label and og = 1 + #(outside labels
incomparable to x).

This script checks the last equivalence against hypotheses.certificate on every
fork cut of every good pair (no bottom fork) of every width<=3 poset with at
most NMAX elements, and counts the fork cuts that are single-certified, only
weighted-certified, or uncertified, split by whether D has a top.

Usage: python fork-symbolic.py NMAX
"""
import json
import sys
import time
from collections import Counter

from posets import generate, ups, bits
from hypotheses import Branch, certificate, popcount
from census import is_chain


def minimal(down, mask):
    return [z for z in bits(mask) if down[z] & mask == 0]


def maximal(up, mask):
    return [z for z in bits(mask) if up[z] & mask == 0]


def main():
    nmax = int(sys.argv[1])
    t0 = time.time()
    for n, posets in generate(nmax):
        st = Counter()
        examples = {}
        for P in posets:
            if is_chain(P):
                continue
            up = ups(P)
            for a in range(n):
                for b in range(n):
                    if a == b or (P[a] >> b) & 1 or (P[b] >> a) & 1 or P[a] & ~P[b]:
                        continue
                    br = Branch(P, up, a, b)
                    if len(minimal(P, br.mask & ~(1 << b))) == 2:
                        continue  # bottom fork: never certified (kernel-checked)
                    for D in br.ideals():
                        if D == 0 or D == br.mask or not (D >> b) & 1:
                            continue
                        O = br.mask & ~D
                        mins = minimal(P, O)
                        if len(mins) < 2:
                            continue
                        mx = maximal(up, D)
                        assert len(mx) <= 2
                        ls = [popcount(br.lower[u]) for u in mx]
                        dD = popcount(D)
                        if len(mx) == 1:
                            credit = dD
                        else:
                            credit = max(min(ls), 2 * max(ls) - dD)
                        og = min(popcount(O & ~up[x]) for x in bits(O))
                        og_min = min(popcount(O & ~up[x]) for x in mins)
                        assert og == og_min
                        sym = og <= credit
                        cert = certificate(br, D)
                        assert sym == (cert is not None and cert[0] == "single"), (P, a, b, D)
                        top = "top" if len(mx) == 1 else "two-maxima"
                        kind = "single" if sym else ("weighted" if cert else "none")
                        st[(top, kind)] += 1
                        key = (top, kind)
                        if key not in examples:
                            examples[key] = {"down": list(P), "a": a, "b": b,
                                             "D": bits(D), "outside": bits(O), "og": og,
                                             "credit": credit}
        print(json.dumps({"n": n, "fork_cuts": {f"{k[0]}/{k[1]}": v for k, v in sorted(st.items())},
                          "seconds": round(time.time() - t0, 1)}), flush=True)
        if n == nmax:
            for k, v in sorted(examples.items()):
                print(json.dumps({"example": f"{k[0]}/{k[1]}", **v}), flush=True)
    print("OK: symbolic single condition agrees with hypotheses.certificate on every fork cut")


if __name__ == "__main__":
    main()
