"""Exclude the eight second- and third-batch budget-44 residual groups."""
from functools import cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PINS = {
    (3, 17): (702, "92b94b5e679b71d2d5abe2dd4100d9cc78e628e296162ccf029d33f16a2d6445"),
    (3, 18): (3258, "98e45a08774b46ac67fa0702ac86fd3da51d0cbe1c7ca80077bb8f415544fd89"),
    (3, 19): (255, "ba5a4df3929c08e1e2134aeeea44eb5e7a078fac508010f441a1b92318362770"),
    (4, 17): (4, "82f4ec4cf0b451ca3a162030955d1a50d1a3be21adf4bb0a1251dd383b040516"),
    (4, 18): (199, "f3d77e5341aba64cd91907c4da947484d3e9d205a60067150e5b062634d264bb"),
    (4, 19): (954, "4cc617c70e6496016923afd50d017b0744f6e5b0cba73998fd9322e6b5d736c3"),
    (5, 19): (14, "b913b5d7356bd0a4fa9fb81eabd079be34752b2b2cdf2106d8216a87502836e6"),
    (5, 20): (120, "ba046dc6a61b581fc30515462313ac903ca1db0aa4084a08d62132e6080ceeb8"),
}
RANKS = [tuple(q for q in range(256) if q.bit_count() == k) for k in range(9)]
LOW = tuple(q for layer in RANKS[:5] for q in layer)
UPPER = frozenset(q for layer in RANKS[4:] for q in layer)
DESCENDING = tuple(q for layer in reversed(RANKS) for q in layer)
ONE_STEP = tuple(tuple(q | (1 << i) for i in range(8) if not q >> i & 1) for q in range(256))
SUBSETS = tuple(tuple(x for x in range(256) if x & q == x) for q in range(256))
THRESHOLD = 219 - 44


@cache
def height_data(raw, holes5, hole6):
    assert 0 <= raw < (1 << len(RANKS[4]))
    holes4 = {q for i, q in enumerate(RANKS[4]) if raw >> i & 1}
    present4 = set(RANKS[4]) - holes4
    assert len(holes5) == len(set(holes5)) and all(q in RANKS[5] for q in holes5)
    assert hole6 is None or hole6 in RANKS[6]
    known = UPPER - holes4 - set(holes5) - {hole6}
    heights = [0] * 256
    for q in DESCENDING:
        heights[q] = int(q in known) + max((heights[x] for x in ONE_STEP[q]), default=0)
    alternate = [0] * 256
    for q in DESCENDING:
        if q in known:
            best = alternate[q] + 1
            for x in SUBSETS[q]:
                alternate[x] = max(alternate[x], best)
    assert alternate == heights
    ex = tuple(t for t in RANKS[3] if not any(t & q == t for q in present4))
    return known, tuple(heights), ex


def co_leaf(ex, h, known, holes5):
    unions = {a | b for a, b in combinations(ex, 2)}
    if len(unions) != 1:
        return False
    u, = unions
    if u.bit_count() != 4 or u in known or h[u] != 3:
        return False
    if set(ex) != {t for t in RANKS[3] if t & u == t} or any(h[t] < 4 for t in ex):
        return False
    if set(holes5) != {q for q in RANKS[5] if q & u == u}:
        return False
    small = [q for q in SUBSETS[u] if q.bit_count() <= 2]
    assert len(small) == 11 and all(h[q] >= 5 for q in small)
    return all(any((q | t).bit_count() > 4 or h[q | t] >= 4 for t in ex)
               for q in LOW if q & u != q)


def cost(traces):
    return sum(2 * q.bit_count() - 8 for q in traces if q.bit_count() >= 5)


def capacity(h, repeats, necessary, leaves, slack):
    total = leaves + 1 + slack // 2
    for q in LOW:
        joins = {q | t for t in repeats if q & t != q}
        if any(h[x] >= 4 for x in joins) or cost(joins | necessary) > slack:
            continue
        height = h[q]
        total += 0 if height >= 6 else 1 if height == 5 else leaves + 1 if height == 4 else 1 << leaves
    return total


def exclude(row, holes5, hole6, alpha, margin):
    t, a, d, b, c = (row[k] for k in ("t", "a", "d", "b", "c"))
    raw = int(row["raw"])
    assert raw.bit_count() == a and d + a + b + c <= 44
    assert len(holes5) == b and (hole6 is not None) == bool(c) and c in (0, 1)
    known, h, ex = height_data(raw, tuple(holes5), hole6)
    assert ex == tuple(row["exceptional"])
    assert (len(ex) == t) if t < 5 else (len(ex) >= 5)
    e_cap = row.get("e", len(ex))
    assert 0 <= e_cap <= len(ex)

    present5 = set(RANKS[5]) & known
    forbidden = {x | y for x, y in combinations(ex, 2)
                 if any((x | y) & f == x | y for f in present5)}
    actual_alpha = max(
        r for r in range(e_cap + 1)
        if any(all(x | y not in forbidden for x, y in combinations(group, 2))
               for group in combinations(ex, r))
    )
    assert actual_alpha == alpha <= 4
    assert margin == 40 - 6 * alpha - 2 * len(ex) - 2 * b - 4 * c <= 0

    if (t, e_cap, alpha, b, c) == (4, 4, 4, 4, 0) and co_leaf(ex, h, known, holes5):
        return "co-leaf", 0

    best = 0
    for r in range(alpha + 1):
        e = row.get("e", r)
        constant = 8 - 2 * (len(ex) - e) - 2 * b - 4 * c
        slope = 8 - 2 * r
        for repeats in combinations(ex, r):
            pair_joins = {x | y for x, y in combinations(repeats, 2)}
            if any(h[join] >= 4 for join in pair_joins):
                continue
            necessary = {x for x in pair_joins if x.bit_count() >= 5}
            charge = cost(necessary)
            if slope == 0:
                assert charge > -constant, ("unclosed four-repeat case", row, holes5, repeats)
                continue
            for leaves in range(4, (-constant - charge) // slope + 1):
                slack = -constant - slope * leaves
                cap = capacity(h, repeats, necessary, leaves, slack)
                assert cap < THRESHOLD, (row, holes5, repeats, leaves, cap)
                best = max(best, cap)
    return "score or capacity", best


def main():
    total_co_leaf = peak = 0
    for group, (count, digest) in PINS.items():
        path = HERE / ("refined-44-%d-%d.json" % group)
        data = path.read_bytes().replace(b"\r\n", b"\n")
        assert sha256(data).hexdigest() == digest
        rows = json.loads(data)["open_cases"]
        assert len(rows) == count
        co_leaf_rows = maximum = 0
        for row, fives, six, alpha, margin in rows:
            assert (row["t"], row["a"]) == group
            verdict, bound = exclude(row, fives, six, alpha, margin)
            co_leaf_rows += verdict == "co-leaf"
            maximum = max(maximum, bound)
        total_co_leaf += co_leaf_rows
        peak = max(peak, maximum)
        print(f"{path.name} {digest}: {count} excluded, {co_leaf_rows} co-leaf, capacity at most {maximum}.")
    assert total_co_leaf == 776 and peak == 104
    print(f"All {sum(n for n, _ in PINS.values())} new rows excluded. Largest finite capacity {peak}.")


if __name__ == "__main__":
    main()
