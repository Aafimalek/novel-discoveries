#!/usr/bin/env python3
"""Census of the fork-cut form of the global reduction (primal only).

For every width<=3 poset that is not a chain, with at most NMAX elements, and
every good pair (a, b) (incomparable, z < a -> z < b) with 3 c(b) <= 2 t:

  chain   : the branch S = {z : b <= z, not a < z} is a chain.  Then
            exists_balanced_of_chain_branch (kernel-checked) applies with no
            further hypothesis.  A branch has no fork cut iff it is a chain.
  bottom  : S \\ {b} has two distinct minimal labels (a fork directly above b).
            Then not_cutCertificate_bottom_fork (kernel-checked) shows the
            pair is never certified.
  forkcert: every fork cut (proper ideal D containing b whose complement in S
            has two minimal labels) has a Lean CutCertificate; by
            certifiedGoodPair_iff_fork this is the full certificate hypothesis.

Per poset we record which of these exist, and assert the two kernel-checked
facts on the data (bottom => not certified; least-outside cuts certified).
Counts are exact integers; certificates are decided exactly (hypotheses.py).

Usage: python census3.py NMAX [NMIN]
"""
import json
import sys
import time

from posets import generate, ups, bits
from hypotheses import extension_counts, Branch, certificate
from census import is_chain


def minimal(down, mask):
    return [z for z in bits(mask) if down[z] & mask == 0]


def main():
    nmax = int(sys.argv[1])
    nmin = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    t0 = time.time()
    for n, posets in generate(nmax):
        if n < nmin:
            continue
        st = {"posets": 0, "chain_pair": 0, "certified_pair": 0,
              "certified_only_nonchain": 0, "pairs_weak": 0, "pairs_chain": 0,
              "pairs_bottom_fork": 0, "pairs_certified": 0,
              "fork_cuts_checked": 0, "fork_cuts_failed": 0, "least_cuts": 0}
        fails = []
        for P in posets:
            if is_chain(P):
                continue
            st["posets"] += 1
            up = ups(P)
            t, N = extension_counts(P)
            chain_pair = cert_pair = False
            for a in range(n):
                for b in range(n):
                    if a == b or (P[a] >> b) & 1 or (P[b] >> a) & 1:
                        continue
                    if P[a] & ~P[b] or 3 * N[a][b] > 2 * t:
                        continue
                    st["pairs_weak"] += 1
                    br = Branch(P, up, a, b)
                    ok = True
                    fork_seen = False
                    for D in br.ideals():
                        if D == 0 or D == br.mask or not (D >> b) & 1:
                            continue
                        mins = minimal(P, br.mask & ~D)
                        if len(mins) == 1:
                            st["least_cuts"] += 1
                            assert certificate(br, D) is not None, (P, a, b, D)
                            continue
                        assert len(mins) == 2, (P, a, b, D)   # width three
                        fork_seen = True
                        st["fork_cuts_checked"] += 1
                        if certificate(br, D) is None:
                            st["fork_cuts_failed"] += 1
                            ok = False
                            break
                    bottom = len(minimal(P, br.mask & ~(1 << b))) == 2
                    if bottom:
                        st["pairs_bottom_fork"] += 1
                        assert not ok, (P, a, b)
                    if not fork_seen:
                        st["pairs_chain"] += 1
                        chain_pair = True
                    if ok:
                        st["pairs_certified"] += 1
                        cert_pair = True
            st["chain_pair"] += chain_pair
            st["certified_pair"] += cert_pair
            st["certified_only_nonchain"] += cert_pair and not chain_pair
            if not cert_pair and len(fails) < 5:
                fails.append(list(P))
        print(json.dumps({"n": n, **st, "uncertified_posets": fails,
                          "seconds": round(time.time() - t0, 1)}), flush=True)


if __name__ == "__main__":
    main()
