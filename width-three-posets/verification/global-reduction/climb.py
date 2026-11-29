#!/usr/bin/env python3
"""Hill-climb over three-chain posets (width <= 3 by construction) to minimise
the number of good pairs that satisfy every hypothesis of the cut-certificate
theorem with 3 c(b) <= 2 t, in P and in its dual.

score = sum over passing pairs of (1 + (2/3 - Pr(a<b)))  (0 = counterexample)

Usage: python climb.py SEED START STEPS   START = cyclic:k:s | random:n
"""
import json
import random
import sys
from fractions import Fraction

from posets import ups
from search import closure, passing_pairs


def score(down):
    total = Fraction(0)
    for d in (down, tuple(ups(down))):
        p, t, N = passing_pairs(d)
        for a, b, _ in p:
            total += 1 + Fraction(2, 3) - Fraction(N[a][b], t)
    return total


def cyclic(k, s):
    n = 3 * k
    chain = [i // k for i in range(n)]
    rel = set()
    for c in range(3):
        for i in range(k - 1):
            rel.add((c * k + i, c * k + i + 1))
        for i in range(k - s):
            rel.add((c * k + i, ((c + 1) % 3) * k + i + s))
    return n, chain, rel


def is_acyclic(n, rel):
    down = closure(n, rel)
    return all(not (down[v] >> v & 1) for v in range(n))


def main():
    seed, start, steps = int(sys.argv[1]), sys.argv[2], int(sys.argv[3])
    rng = random.Random(seed)
    kind, *args = start.split(":")
    if kind == "cyclic":
        n, chain, rel = cyclic(*map(int, args))
    else:
        n = int(args[0])
        chain = [rng.randrange(3) for _ in range(n)]
        rel = set()
        last = [None] * 3
        for i in range(n):
            if last[chain[i]] is not None:
                rel.add((last[chain[i]], i))
            last[chain[i]] = i
    chain_edges = {(u, v) for (u, v) in rel if chain[u] == chain[v]}
    cur = score(closure(n, rel))
    print(json.dumps({"start": start, "score": float(cur)}), flush=True)
    for step in range(steps):
        u, v = rng.sample(range(n), 2)
        if chain[u] == chain[v]:
            continue
        rel2 = set(rel) ^ {(u, v)}
        if (u, v) in chain_edges or not is_acyclic(n, rel2):
            continue
        s2 = score(closure(n, rel2))
        if s2 <= cur:
            rel, cur = rel2, s2
            if s2 < cur + 1:
                pass
        if cur == 0:
            break
        if step % 50 == 0:
            print(json.dumps({"step": step, "score": float(cur)}), flush=True)
    down = closure(n, rel)
    print(json.dumps({"final_score": str(cur), "n": n, "down": list(down),
                      "rel": sorted(rel)}), flush=True)


if __name__ == "__main__":
    main()
