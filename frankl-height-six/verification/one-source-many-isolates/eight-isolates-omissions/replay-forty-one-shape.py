#!/usr/bin/env python3
"""Check every equality shape for two missing intersecting sixes at budget 41."""
from itertools import combinations


def subsets(points, rank):
    return {frozenset(row) for row in combinations(sorted(points), rank)}


def pair_intersections(rows):
    return {a & b for a, b in combinations(rows, 2)}


def verify():
    core = frozenset(range(5))
    left, right = core | {5}, core | {6}
    matches = []
    checked = 0
    for lf in combinations(sorted(subsets(left, 5), key=lambda row: tuple(sorted(row))), 5):
        for rf in combinations(sorted(subsets(right, 5), key=lambda row: tuple(sorted(row))), 5):
            checked += 1
            fives = set(lf) | set(rf)
            l4, r4 = pair_intersections(lf), pair_intersections(rf)
            if len(fives) > 9 or len(l4 | r4) > 16:
                continue
            shared = l4 & r4
            if len(shared) != 4 or len(l4) != 10 or len(r4) != 10:
                raise AssertionError("wrong rank-four intersections")
            fifth = set.intersection(*(set(row) for row in shared))
            if len(fifth) != 1:
                raise AssertionError("wrong common point")
            w, = fifth
            matches.append(w)
            selected = []
            for six, rank4 in [(left, l4), (right, r4)]:
                triples = subsets(six, 3)
                max_degree = {row for row in triples if sum(row <= q for q in rank4) == 3}
                if len(max_degree) != 10 or max_degree != {row for row in triples if w in row}:
                    raise AssertionError("wrong rank-three equality set")
                selected.append(max_degree)
            missing = selected[0] | selected[1] | l4 | r4 | fives | {left, right}
            if len(missing) != 41 or any(7 in row for row in missing):
                raise AssertionError("wrong budget or outside point")
            present = set().union(*(subsets(range(8), k) for k in range(3, 9))) - missing
            for row in subsets(range(8), 3):
                if 7 not in row and row | {7} not in present:
                    raise AssertionError("outside-point rank-four extension absent")

    if checked != 36 or sorted(matches) != sorted(core):
        raise AssertionError("wrong normalized equality search")
    for w in sorted(matches):
        print(f"common point {w}, rank omissions (14, 16, 9, 2), outside 7 in no hole")
    print(f"Checked all {checked} pairs of five-hole choices. {len(matches)} labelled equality shapes.")


if __name__ == "__main__":
    verify()
