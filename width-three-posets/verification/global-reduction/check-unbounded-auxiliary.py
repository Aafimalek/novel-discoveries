#!/usr/bin/env python3
"""Replay auxiliary-label obstructions on disjoint equal chains."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path


def labels(n, chains):
    return [(chain, i) for chain in range(chains) for i in range(1, n + 1)]


def order_fibre(n, chains, aux):
    deleted = {(0, 1), (1, 1), *aux}
    return tuple(label for label in labels(n, chains) if label not in deleted)


def shuffle_ways(a, b, c):
    return comb(a + b + c, a) * comb(b + c, b)


def formula_counts(n, retained):
    """Count the extreme fibre by cutting after the last retained A and B."""
    a_last = max(i for chain, i in retained if chain == 0)
    b_first = min(i for chain, i in retained if chain == 1)
    b_last = max(i for chain, i in retained if chain == 1)
    c_first = min(i for chain, i in retained if chain == 2)
    total = ba = 0
    for j in range(b_first):
        for h in range(c_first):
            # j, h count B and C letters before the final retained A.
            prefix = shuffle_ways(a_last - 1, j, h)
            prefix_ba, rem = divmod(prefix * j, a_last - 1 + j)
            assert rem == 0
            for x in range(n - a_last + 1):
                for y in range(c_first - h):
                    # x, y count A and C letters between the two cuts.
                    middle = shuffle_ways(x, b_last - j - 1, y)
                    suffix = shuffle_ways(n - a_last - x, n - b_last, n - h - y)
                    total += prefix * middle * suffix
                    ba += prefix_ba * middle * suffix
    return total - ba, ba


def dp_counts(n, chains, retained):
    """Independently count both orders by exposing one chain head at a time."""
    retained_set = set(retained)
    prefix = [[0] * (n + 1) for _ in range(chains)]
    for chain, row in enumerate(prefix):
        for i in range(1, n + 1):
            row[i] = row[i - 1] + ((chain, i) in retained_set)

    @cache
    def count(state, first):
        if all(i == n for i in state):
            return int(first == 0), int(first == 1)
        used = sum(prefix[chain][i] for chain, i in enumerate(state))
        ab = ba = 0
        for chain, i in enumerate(state):
            if i == n:
                continue
            next_label = (chain, i + 1)
            if next_label in retained_set and next_label != retained[used]:
                continue
            winner = chain if first == -1 and chain in (0, 1) else first
            add_ab, add_ba = count(state[:chain] + (i + 1,) + state[chain + 1:], winner)
            ab += add_ab
            ba += add_ba
        return ab, ba

    return count((0,) * chains, -1)


def all_words(n, chains):
    """Generate complete chain shuffles directly, with no fibre restriction."""
    def visit(order, used):
        if len(order) == n * chains:
            yield tuple(order)
        for chain, i in enumerate(used):
            if i == n:
                continue
            order.append((chain, i + 1))
            used[chain] += 1
            yield from visit(order, used)
            used[chain] -= 1
            order.pop()
    yield from visit([], [0] * chains)


def verify_obstruction(n, k):
    pool = [label for label in labels(n, 3) if label not in {(0, 1), (1, 1)}]
    cases = 0
    maximum = None
    for size in range(k + 1):
        for aux in combinations(pool, size):
            retained = order_fibre(n, 3, aux)
            exact = formula_counts(n, retained)
            check = dp_counts(n, 3, retained)
            assert exact == check and exact[0] > 2 * exact[1]
            margin = 2 * exact[1] - exact[0]
            maximum = margin if maximum is None else max(maximum, margin)
            cases += 1
    print(f"three chains n={n}, k={k}: {cases} extreme fibres, maximum margin {maximum}")


def direct_margin(n, chains, aux):
    a, b = (0, 1), (1, 1)
    deleted = {a, b, *aux}
    results = defaultdict(Counter)
    for order in all_words(n, chains):
        fibre = tuple(label for label in order if label not in deleted)
        results[fibre][order.index(a) < order.index(b)] += 1
    return len(results), min(2 * counts[False] - counts[True] for counts in results.values())


def main():
    source = Path(__file__).read_bytes().replace(b"\r\n", b"\n")
    print(f"{sha256(source).hexdigest()}  {Path(__file__).name} (LF)")
    for n, k in ((3, 0), (5, 1), (7, 2), (9, 3)):
        verify_obstruction(n, k)
    for n in range(2, 9):
        k = (n - 1) // 2
        count, margin = direct_margin(n, 2, {(1, i) for i in range(2, k + 2)})
        assert margin >= 0
        if k:
            # Check every auxiliary choice below the candidate optimum.
            pool = [label for label in labels(n, 2) if label not in {(0, 1), (1, 1)}]
            for aux in combinations(pool, k - 1):
                ab, ba = dp_counts(n, 2, order_fibre(n, 2, aux))
                assert ab > 2 * ba
        print(f"two chains n={n}: exact auxiliary minimum {k}, {count} fibres, least margin {margin}")
    for n in range(2, 5):
        count, margin = direct_margin(n, 3, {(1, i) for i in range(2, n + 1)})
        assert margin >= 0
        print(f"three chains n={n}: deleting all B followers gives {count} fibres, least margin {margin}")


if __name__ == "__main__":
    main()
