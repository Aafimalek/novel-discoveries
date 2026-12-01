#!/usr/bin/env python3
"""Census of the dual-closed global statement: P or its dual has a certified good pair.

`DualCertificateReduction` (DualReduction.lean) asks, for every width<=3
poset P that is not a chain, for a CertifiedGoodPair in P or in the order dual
of P.  This script decides, for every isomorphism class with at most NMAX
elements, whether P has a certified good pair ("primal verdict"), with early
exit, and then evaluates the dual of every primal failure.

Primal verdict (exact, same definitions as census3.py / hypotheses.py):
  a good pair (a, b) (incomparable, z < a -> z < b) with 3 c(a,b) <= 2 t such that
    * its branch S = {z : b <= z, not a < z} is a chain (then every cut has a
      single certificate: singleCertificate_of_chain_branch, kernel-checked), or
    * S \\ {b} has a unique minimal label and every fork cut of S has a Lean
      CutCertificate (certifiedGoodPair_iff_fork; a bottom fork is never
      certified: no_bottom_fork_of_certifiedGoodPair, both kernel-checked).
Only fork cuts are tested; least-outside cuts are certified by
singleCertificate_of_least_outside (kernel-checked; census3.py also asserts it
on all data up to 10 elements).

Classes of size n are streamed: each class of size n-1 is extended by a new
maximal element over every admissible ideal, reduced to the canonical form of
posets.py, and deduplicated in a set of packed integers, so level n is never
stored as tuples.  Linear-extension counts are exact integers.

Usage: python census-dual.py NMAX [NMIN] [--dump FILE]
  --dump FILE  write the primal failures and their duals (JSON) to FILE
"""
import argparse
import json
from itertools import groupby
from pathlib import Path
import sys
import time

from posets import canonical, ideals, width_le, ups, bits
from hypotheses import extension_counts, Branch, certificate


def pack(P):
    n = len(P)
    k = 0
    for i, m in enumerate(P):
        k |= m << (n * i)
    return k


def is_chain(down):
    n = len(down)
    return sorted(bin(d).count("1") for d in down) == list(range(n))


def minimal(down, mask):
    return [z for z in bits(mask) if down[z] & mask == 0]


def certified_pair(P):
    """First certified good pair (a, b, kind) of P, or None; also returns t, N."""
    n = len(P)
    up = ups(P)
    t, N = extension_counts(P)
    comp = [P[z] | up[z] | (1 << z) for z in range(n)]
    later = []
    for a in range(n):
        for b in range(n):
            if a == b or (P[a] >> b) & 1 or (P[b] >> a) & 1:
                continue
            if P[a] & ~P[b] or 3 * N[a][b] > 2 * t:
                continue
            S = [z for z in range(n) if (z == b or (P[z] >> b) & 1) and not (P[z] >> a) & 1]
            mask = sum(1 << z for z in S)
            if all(comp[z] & mask == mask for z in S):
                return (a, b, "chain"), t, N
            if len(minimal(P, mask & ~(1 << b))) == 1:
                later.append((a, b))
    for a, b in later:
        br = Branch(P, up, a, b)
        ok = True
        for D in br.ideals():
            if D == 0 or D == br.mask or not (D >> b) & 1:
                continue
            if len(minimal(P, br.mask & ~D)) < 2:
                continue
            if certificate(br, D) is None:
                ok = False
                break
        if ok:
            return (a, b, "fork-certified"), t, N
    return None, t, N


def bottom_fork_profile(P, t, N):
    """Weak good pairs of P with Pr(a<b), for reporting failures."""
    n = len(P)
    out = []
    for a in range(n):
        for b in range(n):
            if a == b or (P[a] >> b) & 1 or (P[b] >> a) & 1 or P[a] & ~P[b]:
                continue
            if 3 * N[a][b] <= 2 * t:
                out.append([a, b, N[a][b]])
    return out


def stream_level(prev, n):
    seen = set()
    m = n - 1
    for P in prev:
        for I in ideals(P):
            rest = ((1 << m) - 1) & ~I
            if not width_le(P, rest, 2):
                continue
            C = canonical(P + (I,))
            k = pack(C)
            if k in seen:
                continue
            seen.add(k)
            yield C


def python_levels(nmax, nmin):
    level = [canonical((0,))]
    for n in range(1, nmax + 1):
        source = iter(level) if n == 1 else stream_level(level, n)
        if n < nmax:
            level = list(source)
            source = iter(level)
        if n >= nmin:
            yield n, source


def input_rows(lines):
    for number, line in enumerate(lines, 1):
        n, *down = map(int, line.split())
        if len(down) != n or not 1 <= n <= 11 or any(not 0 <= d < 1 << n for d in down):
            raise ValueError(f"invalid downset row at line {number}")
        yield tuple(down)


def input_levels(lines, nmax, nmin):
    next_n = nmin
    for n, source in groupby(input_rows(lines), key=len):
        if n != next_n or n > nmax:
            raise ValueError(f"expected level {next_n}, received {n}")
        yield n, source
        next_n += 1
    if next_n <= nmax:
        raise ValueError(f"class stream stopped before level {next_n}")


def run(levels):
    t0 = time.monotonic()
    dumped = []
    for n, source in levels:
        st = {"classes": 0, "posets": 0, "chain_witness": 0, "fork_witness": 0,
              "primal_fail": 0, "dual_of_fail_certified": 0, "both_fail": 0}
        fails = []
        for P in source:
            st["classes"] += 1
            if st["classes"] % 100000 == 0:
                print(json.dumps({"progress_n": n, **st, "seconds": round(time.monotonic() - t0, 1)}),
                      file=sys.stderr, flush=True)
            if is_chain(P):
                continue
            st["posets"] += 1
            w, t, N = certified_pair(P)
            if w is not None:
                st["chain_witness" if w[2] == "chain" else "fork_witness"] += 1
                continue
            st["primal_fail"] += 1
            D = canonical(tuple(ups(P)))
            wd, td, Nd = certified_pair(D)
            rec = {"down": list(P), "t": t, "weak_pairs": bottom_fork_profile(P, t, N),
                   "dual": list(D), "dual_witness": wd}
            if wd is None:
                st["both_fail"] += 1
            else:
                st["dual_of_fail_certified"] += 1
            fails.append(rec)
        print(json.dumps({"n": n, **st, "seconds": round(time.monotonic() - t0, 1)}), flush=True)
        for row in fails:
            print(json.dumps(row), flush=True)
        dumped.extend(fails)
    return dumped


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("nmax", type=int)
    parser.add_argument("nmin", type=int, nargs="?", default=1)
    parser.add_argument("--dump", type=Path)
    parser.add_argument("--classes", help="certify a class stream from generate-width-three; use - for stdin")
    args = parser.parse_args()
    if not 1 <= args.nmin <= args.nmax <= 11:
        parser.error("expected 1 <= NMIN <= NMAX <= 11")
    if args.classes == "-":
        dumped = run(input_levels(sys.stdin, args.nmax, args.nmin))
    elif args.classes is not None:
        with Path(args.classes).open() as source:
            dumped = run(input_levels(source, args.nmax, args.nmin))
    else:
        dumped = run(python_levels(args.nmax, args.nmin))
    if args.dump:
        args.dump.write_text(json.dumps(dumped) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
