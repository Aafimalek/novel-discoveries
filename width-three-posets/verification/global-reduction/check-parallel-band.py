#!/usr/bin/env python3
"""Replay ordinal parallel-band certificates with full linear extensions."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path

from independent import certified, check_order, extensions


def chain(n):
    return [(1 << i) - 1 for i in range(n)]


def make_band(parts, low, high):
    """Return the strict order matrix and its parallel components."""
    down = chain(low)
    bases = []
    for part in parts:
        offset = len(down)
        bases.append(tuple(range(offset, offset + len(part))))
        down.extend((x << offset) | ((1 << low) - 1) for x in part)
    for _ in range(high):
        down.append((1 << len(down)) - 1)
    order = [[bool(value >> u & 1) for value in down] for u in range(len(down))]
    return order, bases


def split_orders(all_orders, parts):
    owner = {x: j for j, part in enumerate(parts) for x in part}
    fibres = defaultdict(Counter)
    a, b = parts[0][0], parts[1][0]
    for word in all_orders:
        local = [[] for _ in parts]
        for x in word:
            if x in owner:
                local[owner[x]].append(x)
        key = tuple(tuple(piece) for piece in local)
        fibres[key][word.index(a) < word.index(b)] += 1
    return fibres


def verify_band(tag, parts, low, high, good):
    order, bases = make_band(parts, low, high)
    n = len(order)
    le = check_order(n, order)
    fibres = split_orders(extensions(n, order), bases)
    m, ell = len(parts[0]), len(parts[1])
    a = bases[0][0]
    b = bases[1][0]
    worst = 0
    for key, counts in fibres.items():
        rank = key[0].index(a) + 1
        expected = Fraction(comb(m, rank), comb(m + ell, rank))
        observed = Fraction(counts[True], counts.total())
        assert observed == expected <= Fraction(m, m + ell)
        worst = max(worst, observed)
    if good:
        assert worst <= Fraction(2, 3)
        branch, failing = certified(n, order, le, a, b)
        assert branch == list(bases[1]) and not failing
    else:
        assert worst > Fraction(2, 3)
    print(f"{tag}: {len(fibres)} internal-order fibres; largest Pr(a<b) = {worst}")


def verify_connected_obstruction():
    order, bases = make_band([chain(3)] * 3, 1, 1)
    n = len(order)
    assert all(order[0][j] for j in range(1, n))
    for label, relation in (("primal", order), ("dual", list(zip(*order)))):
        check_order(n, relation)
        words = extensions(n, relation)
        assert len(words) == 1680
        blocks = tuple(base if label == "primal" else base[::-1] for base in bases)
        for u, v in combinations(blocks, 2):
            for a, b in ((u[0], v[0]), (v[0], u[0])):
                # Put a's chain first, then b's chain, then the third chain.
                other = next(block for block in blocks if block not in (u, v))
                own, rival = (u, v) if a == u[0] else (v, u)
                key = ((0,) if label == "primal" else (n - 1,)) + tuple(
                    x for block in (own, rival, other) for x in block if x not in (a, b)
                ) + ((n - 1,) if label == "primal" else (0,))
                counts = Counter(w.index(a) < w.index(b) for w in words
                                 if tuple(x for x in w if x not in (a, b)) == key)
                assert counts and 2 * counts[False] - counts[True] == -1
        print(f"connected {label}: 1,680 full extensions; six head-pair fibres each have margin -1")


def main():
    for name in (Path(__file__).name, "independent.py"):
        raw = Path(__file__).with_name(name).read_bytes().replace(b"\r\n", b"\n")
        print(f"{sha256(raw).hexdigest()}  {name} (LF)")
    verify_connected_obstruction()
    verify_band("fork vs chain", [[0, 0, 3], chain(2)], 1, 0, True)
    verify_band("diamond vs chain", [[0, 1, 1, 7], chain(2)], 2, 2, True)
    verify_band("three components", [chain(2), chain(1), chain(3)], 1, 1, True)
    verify_band("outside size threshold", [chain(3), chain(1)], 0, 1, False)


if __name__ == "__main__":
    main()
