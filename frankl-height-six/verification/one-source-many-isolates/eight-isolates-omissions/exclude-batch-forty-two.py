"""Replay the rank-capacity exclusions of the two budget-42 residual groups."""

from functools import cache
import importlib.util
from itertools import combinations
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
RANK4 = [q for q in range(256) if q.bit_count() == 4]


def load(name):
    return json.loads((HERE / name).read_bytes())["open_cases"]


def known_traces(row, holes5, hole6):
    holes4 = {q for i, q in enumerate(RANK4) if int(row["raw"]) >> i & 1}
    assert len(holes4) == row["a"]
    assert len(set(holes5)) == row["b"] and all(q.bit_count() == 5 for q in holes5)
    assert (hole6 is not None) == bool(row["c"])
    if hole6 is not None:
        assert hole6.bit_count() == 6
    known = {q for q in range(256) if q.bit_count() >= 4} - holes4 - set(holes5) - {hole6}
    return known


def independent_heights(known):
    @cache
    def strict_height(q):
        return max((1 + strict_height(r) for r in known if q != r and q & r == q), default=0)

    return [int(q in known) + strict_height(q) for q in range(256)]


def compare_reference(known, heights):
    spec = importlib.util.spec_from_file_location("reference", HERE / "exclude-forty-one.py")
    reference = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reference)
    assert reference.chain_heights(known) == heights


def three_triple_cases():
    cases = load("refined-42-3-17.json")
    assert len(cases) == 90 and len({row["raw"] for row, *_ in cases}) == 90
    totals = {4: set(), 5: set()}
    for row, holes5, hole6, alpha, margin in cases:
        assert tuple(row[k] for k in ("t", "a", "d", "b", "c", "e")) == (3, 17, 17, 7, 1, 3)
        assert (alpha, margin) == (3, -2)
        exceptional = set(row["exceptional"])
        known = known_traces(row, holes5, hole6)
        assert len(exceptional) == 3
        assert all(q.bit_count() == 3 and not any(q & r == q for r in known & set(RANK4))
                   for q in exceptional)
        heights = independent_heights(known)
        compare_reference(known, heights)
        for leaves in totals:
            max_fives = (10 - 2 * leaves) // 2
            total = max_fives + leaves + 1
            for q in range(256):
                if q.bit_count() > 4:
                    continue
                joins = {q | t for t in exceptional if q & t != q}
                if any(j.bit_count() >= 6 or heights[j] >= 4 for j in joins):
                    continue
                if sum(j.bit_count() == 5 for j in joins) > max_fives:
                    continue
                h = heights[q]
                total += 0 if h >= 6 else 1 if h >= 5 else leaves + 1 if h >= 4 else 2**leaves
            assert total < 177
            totals[leaves].add(total)
    assert totals == {4: {53}, 5: {68}}
    print("All 90 three-triple residuals give avoiding capacities 53 (L=4) and 68 (L=5).")


def verify_four_core(row, holes5, hole6, alpha, margin):
    assert tuple(row[k] for k in ("t", "b", "c", "e")) == (4, 4, 0, 4)
    assert (alpha, margin) == (4, 0)
    known = known_traces(row, holes5, hole6)
    heights = independent_heights(known)
    compare_reference(known, heights)
    exceptional = set(row["exceptional"])
    core, = {a | b for a, b in combinations(exceptional, 2)}
    assert core.bit_count() == 4 and core not in known and heights[core] == 3
    assert exceptional == {q for q in range(256) if q.bit_count() == 3 and q & core == q}
    assert set(holes5) == {q for q in range(256) if q.bit_count() == 5 and q & core == core}
    assert all(heights[t] >= 4 for t in exceptional)
    for q in range(256):
        if q.bit_count() <= 4 and q & core != q:
            assert all((q | t).bit_count() > 4 or heights[q | t] >= 4 for t in exceptional)
    assert sum(q.bit_count() <= 2 and q & core == q for q in range(256)) == 11


def four_triple_cases():
    cases = load("refined-42-4-17.json")
    assert len(cases) == 2 and {row["d"] for row, *_ in cases} == {20, 21}
    baseline, = [case for case in load("refined-forty-one.json") if case[0]["t"] == 4]
    for row, holes5, hole6, alpha, margin in cases:
        assert row["a"] == 17
        assert (row["raw"], row["exceptional"], holes5, hole6) == (
            baseline[0]["raw"], baseline[0]["exceptional"], baseline[1], baseline[2])
        verify_four_core(row, holes5, hole6, alpha, margin)
    print("Both (4,17) residuals share the old co-leaf core, with leaf score at least 177 - 11.")

    cases = load("refined-42-4-18.json")
    assert len(cases) == 36 and len({row["raw"] for row, *_ in cases}) == 36
    for row, holes5, hole6, alpha, margin in cases:
        assert (row["a"], row["d"]) == (18, 20)
        verify_four_core(row, holes5, hole6, alpha, margin)
    print("All 36 (4,18) residuals meet the co-leaf core test and give the same positive score.")


if __name__ == "__main__":
    three_triple_cases()
    four_triple_cases()
