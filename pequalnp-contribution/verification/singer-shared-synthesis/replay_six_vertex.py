#!/usr/bin/env python3
"""Replay all connected six-vertex restrictions of one Singer witness orbit."""

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import subprocess

from replay import problem


PAIRS = tuple(combinations(range(6), 2))
PAIR_BITS = {pair: 1 << i for i, pair in enumerate(PAIRS)}


def bits(mask):
    while mask:
        one = mask & -mask
        yield one.bit_length() - 1
        mask ^= one


def permute_code(code, permutation):
    return sum(PAIR_BITS[tuple(sorted((permutation[a], permutation[b])))]
               for i, (a, b) in enumerate(PAIRS) if code & (1 << i))


CANONICAL = {}


def canonical(code):
    if code not in CANONICAL:
        target = min(permute_code(code, p) for p in permutations(range(6)))
        for permutation in permutations(range(6)):
            variant = permute_code(target, permutation)
            inverse = tuple(permutation.index(i) for i in range(6))
            best = CANONICAL.setdefault(variant, (target, inverse))
            if (target, inverse) < best:
                CANONICAL[variant] = (target, inverse)
    return CANONICAL[code]


def projected_profile(profile, labels, perm):
    return sum(1 << perm[i] for i, label in enumerate(labels) if profile & (1 << label))


def connected(one, within, neighbours):
    reached = one
    while True:
        expanded = reached
        for v in bits(reached):
            expanded |= neighbours[v] & within
        if reached == expanded:
            return reached
        reached = expanded


def connected_sets(neighbours):
    active = tuple(range(1, 13)) + tuple(range(14, 26))
    layer = {1 << v for v in active}
    for _ in range(5):
        following = set()
        for mask in layer:
            boundary = 0
            for v in bits(mask):
                boundary |= neighbours[v]
            following.update(mask | (1 << i) for i in bits(boundary & ~mask))
        layer = following
    independent = {
        mask for labels in combinations(active, 6)
        if connected(1 << labels[0], mask := sum(1 << v for v in labels), neighbours) == mask
    }
    if layer != independent:
        raise ValueError("connected-subset enumerations disagree")
    return sorted(layer)


def prior_path_rule(mask, neighbours, witnesses):
    degrees = {v: (neighbours[v] & mask).bit_count() for v in bits(mask)}
    ends = [v for v, degree in degrees.items() if degree == 1]
    if len(ends) != 2 or sorted(degrees.values()) != [1, 1, 2, 2, 2, 2]:
        return False
    for start in ends:
        path = [start]
        remaining = mask ^ (1 << start)
        while remaining:
            following, = bits(neighbours[path[-1]] & remaining)
            path.append(following)
            remaining ^= 1 << following
        common = (1 << path[0]) | (1 << path[2])
        larger = common | (1 << path[5])
        if any(a & common == common and b & larger == larger
               for a, b in (witnesses, witnesses[::-1])):
            return True
    return False


class OldGame:
    def __init__(self, neighbours, witnesses):
        self.neighbours = neighbours
        self.witnesses = witnesses
        self.points = sum(1 << i for i in range(1, 13))

    def components(self, mask):
        while mask:
            part = connected(mask & -mask, mask, self.neighbours)
            yield part
            mask ^= part

    def compatible_one_fanout(self, mask):
        w1, w2 = self.witnesses
        classes = {}
        for v in bits(mask):
            nb = mask & self.neighbours[v]
            classes[nb] = classes.get(nb, 0) | (1 << v)
        for nb, group in classes.items():
            a_side = self.points if nb & self.points else ~self.points
            support = group
            while support:
                rest = mask ^ support
                nonisolated = sum(1 << v for v in bits(rest) if self.neighbours[v] & rest)
                a1, a2 = nonisolated & a_side, nonisolated & ~a_side
                if a1 and a2 and all(self.neighbours[v] & rest == (a2 if a1 & (1 << v) else a1)
                                     for v in bits(a1 | a2)):
                    c = nb & ~a1
                    if any(not (wa & (a2 | support) or wb & a1 or (wb & support and wb & c))
                           for wa, wb in ((w1, w2), (w2, w1))):
                        return True
                support = (support - 1) & group
        return False

    @cache
    def value(self, mask):
        if mask.bit_count() <= 1:
            return 0
        w1, w2 = self.witnesses
        for v in bits(mask):
            one = 1 << v
            if self.neighbours[v] & mask == mask ^ one:
                leaves = mask ^ one
                return int(all(a & one or b & leaves for a, b in ((w1, w2), (w2, w1))))
        classes = {}
        for v in bits(mask):
            near = self.neighbours[v] & mask
            if near.bit_count() == 1:
                classes[near] = classes.get(near, 0) | (1 << v)
        forced = {(1 << v): (1 << v) for v in bits(mask)}
        for group in classes.values():
            move = group
            while move:
                forced[move] = group
                move = (move - 1) & group
        outcomes = []
        for move, group in forced.items():
            ext = spare = group ^ move
            best = 0
            while True:
                best = max((best, *(self.free(part) for part in self.components(mask & ~(move | ext)))))
                if not ext:
                    break
                ext = (ext - 1) & spare
            outcomes.append(best)
        return max(1 + min(outcomes), 1 if self.compatible_one_fanout(mask) else 2)

    @cache
    def free(self, mask):
        return max((self.value(mask),
                    *(self.free(part) for i in bits(mask) for part in self.components(mask ^ (1 << i)))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--orbit", type=int, default=0)
    args = parser.parse_args()
    incidences, profiles, witnesses, witness_ids = problem(args.orbit)
    neighbours = [0] * 26
    for edge in incidences:
        a, b = bits(edge)
        neighbours[a] |= 1 << b
        neighbours[b] |= 1 << a
    cases = []
    for mask in connected_sets(neighbours):
        labels = tuple(bits(mask))
        code = sum(1 << i for i, (a, b) in enumerate(PAIRS)
                   if (1 << labels[a]) | (1 << labels[b]) in incidences)
        exact, perm = canonical(code)
        negative = sum(1 << w for w in {projected_profile(q, labels, perm) for q in profiles})
        w1, w2 = (projected_profile(w, labels, perm) for w in witnesses)
        cases.append((mask, exact, negative, w1, w2))
    source = "".join(f"{g} {n} {a} {b}\n" for _, g, n, a, b in cases).encode()
    args.scratch.mkdir(parents=True, exist_ok=True)
    (args.scratch / "six-vertex-input.txt").write_bytes(source)
    result = subprocess.run([args.binary.resolve()], input=source, capture_output=True,
                            timeout=35, check=True).stdout
    (args.scratch / "six-vertex-output.txt").write_bytes(result)
    lines = [tuple(map(int, line.split())) for line in result.decode().splitlines()]
    counts = Counter()
    by_graph = Counter()
    candidates = {}
    old = OldGame(neighbours, witnesses)
    for (mask, expected, _, _, _), (code, tables, witness_ok, all_ok) in zip(cases, lines, strict=True):
        if expected != code or not 0 <= all_ok <= witness_ok <= 1:
            raise ValueError("unexpected formula census output")
        path_rule = prior_path_rule(mask, neighbours, witnesses)
        if path_rule and witness_ok:
            raise ValueError("the previous path proof and exact tables disagree")
        by_graph[code, tables] += 1
        counts.update({"connected": 1, "old path rule": path_rule,
                       "witness exclusions": not witness_ok, "all-profile exclusions": not all_ok,
                       "extra profile exclusions": witness_ok and not all_ok})
        if not all_ok and old.free(mask) <= 2:
            counts["new above old minimax"] += 1
            if not path_rule:
                counts["new above old minimax and path rule"] += 1
                candidates.setdefault(code, tuple(bits(mask)))
    probe = sum(1 << v for v in (1, 14, 2, 15, 3, 16))
    if args.orbit == 0:
        i, = [i for i, row in enumerate(cases) if row[0] == probe]
        if lines[i][-2:] != (0, 0) or old.free(probe) != 2:
            raise ValueError("the independently refuted path control failed")
    print(f"Orbit {args.orbit}, witnesses {witness_ids}.")
    print(f"{sha256(source).hexdigest()}  six-vertex-input.txt")
    print(f"{sha256(result).hexdigest()}  six-vertex-output.txt")
    for (graph, tables), count in sorted(by_graph.items()):
        print(f"graph {graph}: {count} restrictions, {tables} unordered output-table pairs")
    for name, count in counts.items():
        print(f"{name}: {count}")
    print("Examples beyond the old minimax and path rule:", sorted(candidates.items()))


if __name__ == "__main__":
    main()
