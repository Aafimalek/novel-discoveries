#!/usr/bin/env python3
"""Random and hill-climbing search for width-three posets in which NO good pair
(a, b) with 3 c(b) <= 2 t satisfies the certificate hypothesis of
exists_balanced_of_cut_certificates (primal and dual both checked).

A random poset is the transitive closure of three chains plus random cross
relations compatible with a random interleaving, so its width is <= 3.
The score of a poset is the number of good pairs (with weakhalf) that pass;
the hill-climb tries to drive it to zero.  Exact arithmetic throughout.

Usage: python search.py SEED TRIALS NMIN NMAX [--climb STEPS]
"""
import json
import random
import sys

from posets import ups
from hypotheses import extension_counts, pair_report, has_balanced


def closure(n, rel):
    down = [0] * n
    for (u, v) in rel:
        down[v] |= 1 << u
    changed = True
    while changed:
        changed = False
        for v in range(n):
            m = down[v]
            acc = m
            for u in range(n):
                if m >> u & 1:
                    acc |= down[u]
            if acc != m:
                down[v] = acc
                changed = True
    return tuple(down)


def random_poset(rng, n, density):
    sizes = [0, 0, 0]
    chain = [rng.randrange(3) for _ in range(n)]  # element i is in chain chain[i]
    # elements are numbered in a random linear extension order 0..n-1
    rel = set()
    last = [None, None, None]
    for i in range(n):
        c = chain[i]
        if last[c] is not None:
            rel.add((last[c], i))
        last[c] = i
    for i in range(n):
        for j in range(i + 1, n):
            if chain[i] != chain[j] and rng.random() < density:
                rel.add((i, j))
    return closure(n, rel), chain, rel


def passing_pairs(down, stop_at=None):
    up = ups(down)
    t, N = extension_counts(down)
    n = len(down)
    passing = []
    for a in range(n):
        for b in range(n):
            if a == b or (down[a] >> b) & 1 or (down[b] >> a) & 1 or down[a] & ~down[b]:
                continue
            if 3 * N[a][b] > 2 * t:
                continue
            rep = pair_report(down, up, t, N, a, b)
            if rep["maxima"] and rep["certificates"]:
                passing.append((a, b, 2 * N[a][b] <= t))
                if stop_at and len(passing) >= stop_at:
                    return passing, t, N
    return passing, t, N


def score(down):
    p, _, _ = passing_pairs(down)
    q, _, _ = passing_pairs(tuple(ups(down)))
    return len(p) + len(q)


def main():
    seed, trials, nmin, nmax = map(int, sys.argv[1:5])
    climb = int(sys.argv[sys.argv.index("--climb") + 1]) if "--climb" in sys.argv else 0
    rng = random.Random(seed)
    found = []
    best = None
    for trial in range(trials):
        n = rng.randint(nmin, nmax)
        density = rng.choice([0.02, 0.05, 0.08, 0.12, 0.2])
        down, chain, rel = random_poset(rng, n, density)
        s = score(down)
        if climb:
            cur = (s, rel, chain)
            for _ in range(climb):
                if cur[0] == 0:
                    break
                rel2 = set(cur[1])
                i, j = sorted(rng.sample(range(n), 2))
                if chain[i] != chain[j]:
                    rel2 ^= {(i, j)}
                d2 = closure(n, rel2)
                s2 = score(d2)
                if s2 <= cur[0]:
                    cur = (s2, rel2, chain)
            s, rel = cur[0], cur[1]
            down = closure(n, rel)
        if best is None or s < best[0]:
            best = (s, n, list(down))
        if s == 0:
            found.append(list(down))
            print(json.dumps({"trial": trial, "n": n, "down": list(down)}), flush=True)
    print(json.dumps({"seed": seed, "trials": trials, "found": len(found),
                      "best_score": best[0], "best_n": best[1], "best": best[2]}), flush=True)


if __name__ == "__main__":
    main()
