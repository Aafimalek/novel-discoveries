"""Independently check the budget-45 capacity using literal subsets."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path

P = frozenset(range(8))
W = P - {7}
SIDES = (W - {5}, W - {6})


def subsets(items, size):
    return {frozenset(subset) for subset in combinations(sorted(items), size)}


def mandatory(size):
    return {s for side in SIDES for s in subsets(side, size) if 0 in s}


h3, h4, h5 = (mandatory(size) for size in (3, 4, 5))
fours = subsets(P, 4)
fives = subsets(P, 5)
lower = set().union(*(subsets(P, size) for size in range(5)))
stats = Counter()
trials = Counter()
peaks = {}


def inspect(exterior_count, repeated, present_fives, four_starts):
    k = exterior_count
    b = 56 - len(present_fives)
    r = len(repeated)
    stats[k, b, r] += 1
    pairs = {left | right for left, right in combinations(repeated, 2)}
    if any(union <= five for union, five in product(pairs, present_fives)):
        return
    pair_score = sum(2 * len(union) - 8 for union in pairs if len(union) > 4)
    assert r != 4
    assert 8 * 11 - 2 * r * 11 - 2 * (k - r) - 2 * b + pair_score > 0

    for leaves in range(4, 11):
        remain = 2 * (r * leaves + k - r + b) - 8 * leaves
        if pair_score > remain:
            continue
        subtotal = leaves + 1 + remain // 2
        for trace in lower:
            trace_joins = {trace | repeat for repeat in repeated if not trace <= repeat}
            if any(join <= five for join, five in product(trace_joins, present_fives)):
                continue
            if sum(2 * len(j) - 8 for j in pairs | trace_joins if len(j) > 4) > remain:
                continue
            if any(trace <= four for four in four_starts):
                subtotal += 1
            elif any(trace <= five for five in present_fives):
                subtotal += leaves + 1
            else:
                subtotal += sum(comb(leaves, size) for size in range(3))
        assert subtotal < 174
        key = k, b, r, leaves
        trials[key] += 1
        peaks[key] = max(subtotal, peaks.get(key, 0))


def main():
    # Split the repeated traces by whether they are compulsory holes.
    independent_candidates = subsets(W, 3) - h3
    for k in (2, 3, 4):
        for r in range(1, k + 1):
            maximum_extra = r if k == 2 else min(r, 4 - k)
            for extra in range(maximum_extra + 1):
                for compulsory, additional in product(subsets(h3, r - extra),
                                                      subsets(independent_candidates, extra)):
                    inspect(k, compulsory | additional, fives - h5, ())

    # Omit one child from the list of four potential exterior four holes.
    for core in h4:
        children = subsets(core, 3)
        for spared in children:
            exterior = children - {spared}
            present_fives = fives - h5 - {core | {7}}
            present_fours = fours - h4 - {trace | {7} for trace in exterior}
            four_starts = {four for four in present_fours
                           if any(four <= five for five in present_fives)}
            for r in range(1, 4):
                for repeated in subsets(exterior & h3, r):
                    inspect(3, repeated, present_fives, four_starts)

    assert sum(stats.values()) == 5051 and sum(trials.values()) == 1070
    assert max(peaks.values()) == 128
    print(f"{sha256(Path(__file__).read_bytes()).hexdigest()}  {Path(__file__).name}")
    print("mandatory star holes by rank 3/4/5: 14/16/9")
    print(f"profiles checked {sum(stats.values())}; capacity checks {sum(trials.values())}")
    for key, maximum in sorted(peaks.items()):
        print(f"{key}: {trials[key]} profiles, capacity at most {maximum}")
    print(f"maximum avoiding capacity {max(peaks.values())} < 174")


if __name__ == "__main__":
    main()
