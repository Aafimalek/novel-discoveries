#!/usr/bin/env python3
"""Refine projected score cases using exact five- and six-hole sets."""
import argparse
import json
from functools import lru_cache
from itertools import combinations
from pathlib import Path


def rank(size):
    return tuple(i for i in range(256) if i.bit_count() == size)


TRIPLES, FOURS, FIVES, SIXES = map(rank, range(3, 7))


def subset(a, b):
    return a & b == a


def membership_mask(layer, predicate):
    return sum(1 << i for i, item in enumerate(layer) if predicate(item))


TRIPLE_SHADOW = tuple(membership_mask(FOURS, lambda q: subset(t, q)) for t in TRIPLES)
FIVE_SUBFOURS = tuple(membership_mask(FOURS, lambda q: subset(q, f)) for f in FIVES)
FIVE_SUPERS = tuple(membership_mask(FIVES, lambda f: subset(q, f)) for q in range(256))
SIX_SUBFIVES = tuple(membership_mask(FIVES, lambda f: subset(f, s)) for s in SIXES)
FIVE_BIT = {f: 1 << i for i, f in enumerate(FIVES)}


def missing_five_mask(holes5):
    return sum(FIVE_BIT[f] for f in holes5)


@lru_cache(maxsize=16384)
def independent_number(exceptional, holes5, cap):
    missing = missing_five_mask(holes5)
    union_has_chain = {
        a | b for a, b in combinations(exceptional, 2)
        if FIVE_SUPERS[a | b] & ~missing
    }
    for size in range(min(cap, len(exceptional)), 0, -1):
        for group in combinations(exceptional, size):
            if all(a | b not in union_has_chain for a, b in combinations(group, 2)):
                return size
    return 0


@lru_cache(maxsize=8192)
def shape(raw):
    mask = int(raw)
    if mask < 0 or mask >> len(FOURS):
        raise ValueError("four-hole mask exceeds its layer")
    exceptional = tuple(t for t, sh in zip(TRIPLES, TRIPLE_SHADOW) if sh & mask == sh)
    eligible5 = tuple(f for f, sh in zip(FIVES, FIVE_SUBFOURS) if (sh & mask).bit_count() >= 4)
    return mask.bit_count(), exceptional, eligible5


@lru_cache(maxsize=16384)
def six_choices(holes5):
    missing = missing_five_mask(holes5)
    return tuple(s for s, sh in zip(SIXES, SIX_SUBFIVES) if (sh & missing).bit_count() >= 5)


def refine(rows, budget):
    input_cases = 0
    exact_cases = 0
    open_cases = []
    for row in rows:
        count4, exceptional, eligible5 = shape(row["raw"])
        if (count4 != row["a"] or list(exceptional) != row["exceptional"]
                or list(eligible5) != row["possibleFives"]):
            raise ValueError("projected row disagrees with independent rank scan")
        if row["a"] + row["b"] + row["c"] + row["d"] > budget or row["c"] not in (0, 1):
            raise ValueError("projected row exceeds the scoped budget")
        input_cases += 1
        for holes5 in combinations(eligible5, row["b"]):
            possible_hole6 = (None,) if not row["c"] else six_choices(holes5)
            if not possible_hole6:
                continue
            cap = row.get("e", len(exceptional))
            alpha = independent_number(exceptional, holes5, cap)
            margin = 40 - 6 * alpha - 2 * len(exceptional) - 2 * row["b"] - 4 * row["c"]
            for hole6 in possible_hole6:
                exact_cases += 1
                if alpha > 4 or margin <= 0:
                    open_cases.append((row, holes5, hole6, alpha, margin))
    return {"projected_cases": input_cases, "feasible_five_six_choices": exact_cases,
            "open_cases": open_cases}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("projected", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--budget", type=int, choices=(41, 42), default=41)
    args = parser.parse_args()
    result = refine(json.loads(args.projected.read_bytes()), args.budget)
    with args.out.open("w", encoding="utf-8", newline="\n") as output:
        json.dump(result, output, separators=(",", ":"))
        output.write("\n")
    for key in ("projected_cases", "feasible_five_six_choices", "open_cases"):
        value = result[key]
        print(f"{key}: {len(value) if isinstance(value, list) else value}")


if __name__ == "__main__":
    main()
