"""Check the exact budget-44 capacity of the two-missing-six cases."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path

W, Z, LEFT, RIGHT, STAR_POINT = 127, 128, 63, 95, 1
RANK = [q.bit_count() for q in range(256)]
LAYERS = [{q for q in range(256) if RANK[q] == rank} for rank in range(9)]
DOWNS = [
    sum(1 << t for t in range(256) if t & q == t)
    for q in range(256)
]
SUPERS_FIVE = [
    sum(1 << f for f in LAYERS[5] if f & q == q)
    for q in range(256)
]
LOW = tuple(q for q in range(256) if RANK[q] <= 4)
SOURCE_MINIMUM = 219 - 44


def star(rank):
    return {q for q in LAYERS[rank] if q & STAR_POINT and
            (q & LEFT == q or q & RIGHT == q)}


HOLES3, HOLES4, HOLES5 = (star(rank) for rank in (3, 4, 5))
INNER3 = {q for q in LAYERS[3] if q & W == q}
INNER4 = {q for q in LAYERS[4] if q & W == q}


def profiles():
    for repeats in combinations(sorted(INNER3), 2):
        rank3_extras = len(set(repeats) - HOLES3)
        if rank3_extras == 2:
            continue
        extra_choices = [0]
        if rank3_extras == 0:
            extra_choices += sorted((INNER4 - HOLES4) | (LAYERS[5] - HOLES5))
        for extra in extra_choices:
            yield repeats, repeats, extra
        if rank3_extras == 0:
            for other in sorted(INNER3 - set(repeats)):
                yield (*repeats, other), repeats, 0


def known_upper(exterior, extra):
    missing = HOLES4 | HOLES5 | {LEFT, RIGHT, extra}
    missing |= {Z | q for q in exterior}
    return [layer - missing for layer in LAYERS[4:]]


def chain_masks(present):
    fours, fives, _, _, _ = present
    five_mask = sum(1 << q for q in fives)
    length_four = 0
    length_five = 0
    # Every present four or five extends to a present six, and all sevens and the eight are present.
    for q in fours | fives:
        length_four |= DOWNS[q]
    for q in fours:
        if SUPERS_FIVE[q] & five_mask:
            length_five |= DOWNS[q]
    return length_four, length_five


def reference_masks(present):
    # Propagate chain lengths over all strict successors, with no use of rank-specific formulas.
    tower = {}
    for layer in reversed(present):
        for q in layer:
            tower[q] = 1 + max((length for r, length in tower.items() if q & r == q), default=0)
    return tuple(sum(1 << q for q in range(256)
                     if any(q & r == q and length >= cutoff for r, length in tower.items()))
                 for cutoff in (4, 5))


def join_cost(joins, length_four):
    if any((length_four >> j) & 1 for j in joins):
        return None
    return sum(2 * RANK[j] - 8 for j in joins if RANK[j] >= 5)


def main():
    assert tuple(map(len, (HOLES3, HOLES4, HOLES5))) == (14, 16, 9)
    assert len(INNER3) == len(INNER4) == 35
    for repeats in combinations(sorted(HOLES3), 3):
        # An exterior-four-only profile cannot allow three repeats.
        assert any(RANK[a | b] == 4 or a | b not in HOLES5 for a, b in combinations(repeats, 2))

    shapes = Counter()
    compatible = Counter()
    capacities = {}
    relaxed_max = 0
    for exterior, repeats, extra in profiles():
        key = len(exterior), RANK[extra]
        shapes[key] += 1
        present = known_upper(exterior, extra)
        length_four, length_five = chain_masks(present)
        pair_join = repeats[0] | repeats[1]
        required = {pair_join}
        pair_cost = join_cost(required, length_four)
        if pair_cost is None or pair_cost > 4:
            continue
        reference_four, reference_five = reference_masks(present)
        assert (length_four, length_five) == (reference_four, reference_five)
        compatible[key] += 1

        b = 56 - len(present[1])
        assert b == 9 + (RANK[extra] == 5)
        for L in (4, 5):
            slack = 2 * b + 2 * (len(exterior) - 2) - 4 * L
            if slack < pair_cost:
                continue
            total = L + 1 + slack // 2
            for q in LOW:
                joins = required | {q | t for t in repeats if q & t != q}
                cost = join_cost(joins, length_four)
                if cost is None or cost > slack:
                    continue
                if (length_five >> q) & 1:
                    total += 1
                elif (length_four >> q) & 1:
                    total += L + 1
                else:
                    total += 1 << L
            # Independent looser capacity: each required join may spend the whole
            # slack, without combining it with other required joins.
            without_joint_budget = L + 1 + slack // 2
            for q in LOW:
                new_joins = [q | t for t in repeats if q & t != q]
                if any((reference_four >> j) & 1 or
                       2 * RANK[j] - 8 > slack for j in new_joins):
                    continue
                if (reference_five >> q) & 1:
                    without_joint_budget += 1
                elif (reference_four >> q) & 1:
                    without_joint_budget += L + 1
                else:
                    without_joint_budget += 1 << L
            assert total <= without_joint_budget < SOURCE_MINIMUM
            relaxed_max = max(relaxed_max, without_joint_budget)
            capacities.setdefault((len(exterior), b, L), Counter())[total] += 1
    assert shapes == {(2, 0): 385, (2, 4): 1729, (2, 5): 4277, (3, 0): 3003}
    assert capacities and all(max(totals) < SOURCE_MINIMUM for totals in capacities.values())
    print(f"source trace lower bound {SOURCE_MINIMUM}")
    print(f"independent looser capacity at most {relaxed_max}")
    print(f"profiles by (exterior fours, extra upper-hole rank): {sorted(shapes.items())}")
    print(f"profiles passing the pair-join test: {sorted(compatible.items())}")
    for key, totals in sorted(capacities.items()):
        print(f"(exterior fours, missing fives, leaves) {key}: {sum(totals.values())} "
              f"compatible profiles, capacity at most {max(totals)}")
    print(f"{sha256(Path(__file__).read_bytes()).hexdigest()}  {Path(__file__).name}")


if __name__ == "__main__":
    main()
