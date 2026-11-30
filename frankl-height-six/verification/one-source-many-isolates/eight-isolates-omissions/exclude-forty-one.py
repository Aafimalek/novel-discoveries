#!/usr/bin/env python3
"""Recheck the exact finite hypotheses in the final budget-41 score arguments."""
import argparse
from itertools import combinations
import json
from pathlib import Path


from typing import Iterable


def rank_masks(lo, hi):
    return [i for i in range(256) if lo <= i.bit_count() <= hi]


def subset(a, b):
    return a & b == a


def chain_heights(known: Iterable[int]):
    ordered = sorted(known, key=int.bit_count, reverse=True)
    heights = {}
    for q in ordered:
        heights[q] = 1 + max((height for upper, height in heights.items()
                              if subset(q, upper)), default=0)
    return [max((height for upper, height in heights.items() if subset(q, upper)), default=0)
            for q in range(256)]


def verify_residual(refined, budget_42_focus):
    residual = json.loads(Path(refined).read_bytes())
    expected = (150, 66, 18) if budget_42_focus else (382, 229, 13)
    if (residual["projected_cases"], residual["feasible_five_six_choices"],
            len(residual["open_cases"])) != expected:
        raise ValueError("unexpected refined residual shape")
    rank4 = rank_masks(4, 4)
    caps = set()
    old_masks = {}
    new = 0
    triple_counts = {16, 17, 18} if budget_42_focus else {16, 17}
    source_min = 177 if budget_42_focus else 178
    for row, holes5, hole6, alpha, margin in residual["open_cases"]:
        t, a, b, c, d, e = (row[x] for x in ("t", "a", "b", "c", "d", "e"))
        exceptional = set(row["exceptional"])
        holes4 = {mask for i, mask in enumerate(rank4) if int(row["raw"]) >> i & 1}
        known = set(rank_masks(4, 8)) - holes4 - set(holes5) - {hole6}
        heights = chain_heights(known)
        if (t, a, b, c, e, alpha, margin) == (3, 16, 7, 1, 3, 3, -2) and d in triple_counts:
            old_masks.setdefault(row["raw"], set()).add(d)
            for leaves in (4, 5):
                max_fives = (10 - 2 * leaves) // 2
                lower_capacity = 0
                for q in rank_masks(0, 4):
                    joins = {t0 | q for t0 in exceptional if not subset(q, t0)}
                    if any(heights[j] >= 4 or j.bit_count() >= 6 for j in joins):
                        continue
                    if sum(j.bit_count() == 5 for j in joins) > max_fives:
                        continue
                    h = heights[q]
                    lower_capacity += 0 if h >= 6 else 1 if h >= 5 else leaves + 1 if h >= 4 else 2**leaves
                total = lower_capacity + max_fives + leaves + 1
                if total >= source_min:
                    raise ValueError("avoiding capacity is insufficient to contradict the source")
                caps.add((leaves, total))
        elif (t, a, b, c, d, e, alpha, margin) == (4, 17, 4, 0, 20, 4, 4, 0):
            new += 1
            unions = {u | v for u, v in combinations(exceptional, 2)}
            if len(unions) != 1:
                raise ValueError("exceptional triples have different joins")
            core, = unions
            if {q for q in rank_masks(3, 3) if subset(q, core)} != exceptional:
                raise ValueError("exceptional triples do not exhaust the core")
            if hole6 is not None or core not in holes4 or {
                    f for f in rank_masks(5, 5) if subset(core, f)} != set(holes5):
                raise ValueError("unexpected core holes")
            if heights[core] != 3 or any(heights[q] < 4 for q in exceptional):
                raise ValueError("wrong chain above the core")
            for q in rank_masks(0, 4):
                if not subset(q, core):
                    for t0 in exceptional:
                        join = q | t0
                        if join.bit_count() <= 4 and heights[join] < 4:
                            raise ValueError("unexpected outside trace can join an exceptional triple")
        else:
            raise ValueError("unexpected score residual")
    if len(old_masks) != 6 or any(ds != triple_counts for ds in old_masks.values()):
        raise ValueError("unexpected residual mask counts")
    if new != (0 if budget_42_focus else 1):
        raise ValueError("unexpected residual partition")
    print(f"Verified six masks for d={sorted(triple_counts)} against {source_min} source traces."
          f" Avoiding capacities {sorted(caps)}.")
    if new:
        print("Verified one four-triple core with all five-extensions missing and the outside join obstruction.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("refined", type=Path)
    parser.add_argument("--budget-42-focus", action="store_true",
                        help="check only budget 42 and (t,a)=(3,16)")
    args = parser.parse_args()
    verify_residual(args.refined, args.budget_42_focus)
