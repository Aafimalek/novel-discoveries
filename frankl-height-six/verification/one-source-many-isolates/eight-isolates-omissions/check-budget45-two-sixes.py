"""Check avoiding capacities in the budget-45 two-missing-six reduction."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path

W, Z, LEFT, RIGHT, STAR_POINT = 127, 128, 63, 95, 1
RANK = [trace.bit_count() for trace in range(256)]
LAYERS = [{trace for trace in range(256) if RANK[trace] == rank} for rank in range(9)]
LOW = tuple(trace for trace in range(256) if RANK[trace] <= 4)
DOWNS = [
    sum(1 << sub for sub in range(256) if trace & sub == sub)
    for trace in range(256)
]
INNER_TRIPLES = sorted(trace for trace in LAYERS[3] if trace & W == trace)
SOURCE_MINIMUM = 219 - 45


def star_holes(rank):
    return {
        trace for trace in LAYERS[rank]
        if trace & STAR_POINT and (trace & LEFT == trace or trace & RIGHT == trace)
    }


MANDATORY3, MANDATORY4, MANDATORY5 = map(star_holes, (3, 4, 5))


def profiles():
    # No exterior five. Rank-four holes need not be specified for this relaxation.
    for exterior_count in (2, 3, 4):
        for repeat_count in range(1, exterior_count + 1):
            for repeated in combinations(INNER_TRIPLES, repeat_count):
                if exterior_count >= 3 and len(set(repeated) - MANDATORY3) > 4 - exterior_count:
                    continue
                yield exterior_count, repeated, 0, None

    # An exterior five uses the last free omission. Its three exterior four
    # children are exactly the exterior four holes, and the fourth hole is internal.
    for inner_four in sorted(MANDATORY4):
        triples = sorted(trace for trace in LAYERS[3] if trace & inner_four == trace)
        for exterior in combinations(triples, 3):
            available = sorted(set(exterior) & MANDATORY3)
            present_four = LAYERS[4] - MANDATORY4 - {trace | Z for trace in exterior}
            for repeat_count in range(1, len(available) + 1):
                for repeated in combinations(available, repeat_count):
                    yield 3, repeated, inner_four | Z, present_four


def below(traces):
    result = 0
    for trace in traces:
        result |= DOWNS[trace]
    return result


def high_charge(joins):
    return sum(2 * RANK[trace] - 8 for trace in joins if RANK[trace] >= 5)


def capacities():
    profiles_checked = Counter()
    cases_checked = Counter()
    peaks = {}
    for exterior_count, repeated, exterior_five, present_four in profiles():
        present_five = LAYERS[5] - MANDATORY5 - {exterior_five}
        under_five = below(present_five)
        b = 56 - len(present_five)
        profile = exterior_count, b, len(repeated)
        profiles_checked[profile] += 1

        pair_joins = {left | right for left, right in combinations(repeated, 2)}
        if any((under_five >> trace) & 1 for trace in pair_joins):
            continue
        pair_charge = high_charge(pair_joins)
        slope = 8 - 2 * len(repeated)
        assert slope > 0
        available_score = 2 * b + 2 * (exterior_count - len(repeated))
        largest_leaf_count = (available_score - pair_charge) // slope
        assert largest_leaf_count <= 10
        if largest_leaf_count < 4:
            continue

        under_four_and_five = below(
            trace for trace in present_four if (under_five >> trace) & 1
        ) if present_four is not None else 0
        for leaves in range(4, largest_leaf_count + 1):
            slack = available_score - slope * leaves
            total = leaves + 1 + slack // 2
            for trace in LOW:
                joins = {trace | t for t in repeated if trace & t != trace}
                if any((under_five >> j) & 1 for j in joins):
                    continue
                if high_charge(pair_joins | joins) > slack:
                    continue
                if (under_four_and_five >> trace) & 1:
                    total += 1
                elif (under_five >> trace) & 1:
                    total += leaves + 1
                else:
                    total += 1 + leaves + comb(leaves, 2)
            key = *profile, leaves
            cases_checked[key] += 1
            peaks[key] = max(peaks.get(key, 0), total)
            assert total < SOURCE_MINIMUM
    return profiles_checked, cases_checked, peaks


def main():
    assert tuple(map(len, (MANDATORY3, MANDATORY4, MANDATORY5))) == (14, 16, 9)
    profile_counts, cases, peaks = capacities()
    assert sum(profile_counts.values()) == 5051
    assert sum(cases.values()) == 1070
    assert max(peaks.values()) == 128 < SOURCE_MINIMUM
    print(f"{sha256(Path(__file__).read_bytes()).hexdigest()}  {Path(__file__).name}")
    print("mandatory star holes by rank 3/4/5: 14/16/9")
    print(f"profiles checked {sum(profile_counts.values())}; capacity checks {sum(cases.values())}")
    for key, peak in sorted(peaks.items()):
        print(f"{key}: {cases[key]} profiles, capacity at most {peak}")
    print(f"maximum avoiding capacity {max(peaks.values())} < {SOURCE_MINIMUM}")


if __name__ == "__main__":
    main()
