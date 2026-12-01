#!/usr/bin/env python3
"""Exact row-semantics test for surplus at most two on a small connected state."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations


def subsets(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def halves(tokens):
    """Unordered nontrivial partitions of formally distinct leaf positions."""
    for mask in range(1, (1 << len(tokens)) - 1, 2):
        yield (tuple(t for i, t in enumerate(tokens) if mask >> i & 1),
               tuple(t for i, t in enumerate(tokens) if not mask >> i & 1))


@lru_cache(maxsize=4096)
def formulas(tokens):
    """Truth vectors of all AND/OR formulas using each token once."""
    if len(tokens) == 1:
        return frozenset(tokens)
    values = set()
    for left, right in halves(tokens):
        for a in formulas(left):
            for b in formulas(right):
                values.update((a & b, a | b))
    return frozenset(values)


class State:
    def __init__(self, n, edges, witnesses):
        self.n = n
        self.full = (1 << n) - 1
        all_pairs = list(combinations(range(n), 2))
        if n < 2 or not edges or not set(edges) <= set(all_pairs):
            raise ValueError("expected a nontrivial graph on dense vertex indices")
        if len(witnesses) != 2 or any(not 0 <= w <= self.full for w in witnesses):
            raise ValueError("expected two witness masks on the given vertex universe")
        neighbours = [0] * n
        for a, b in edges:
            neighbours[a] |= 1 << b
            neighbours[b] |= 1 << a
        reached = 1
        while True:
            extended = reached
            for v in bits(reached):
                extended |= neighbours[v]
            if extended == reached:
                break
            reached = extended
        if reached != self.full:
            raise ValueError("the small-state argument requires a connected graph")

        # Check the conjunction on zero, all singletons and all pairs.
        rows = [0, *(1 << i for i in range(n)), *((1 << a) | (1 << b) for a, b in all_pairs)]
        self.target = sum(1 << (1 + n + i) for i, e in enumerate(all_pairs) if e in edges)
        self.graph_rows = (1 << len(rows)) - 1
        self.w1, self.w2 = 1 << len(rows), 1 << (len(rows) + 1)
        rows.extend(witnesses)
        self.leaves = [sum(1 << i for i, row in enumerate(rows) if row >> v & 1) for v in range(n)]
        classes = {}
        for v, neighbourhood in enumerate(neighbours):
            classes[neighbourhood] = classes.get(neighbourhood, 0) | (1 << v)
        self.supports = [sub for same in classes.values() for sub in subsets(same)]

    def direct(self, mask):
        return tuple(self.leaves[i] for i in bits(mask))

    def signal(self, mask):
        vector = 0
        for leaf in self.direct(mask):
            vector |= leaf
        return vector

    def compatible(self, a, b):
        if ((a & b) & self.graph_rows) != self.target:
            return False
        return (not a & self.w1 and not b & self.w2) or (not a & self.w2 and not b & self.w1)

    def root(self, leaves):
        return any(self.compatible(a, b) for l, r in halves(tuple(sorted(leaves)))
                   for a in formulas(l) for b in formulas(r))

    def merged(self, leaves):
        return any(self.compatible(a, a) for a in formulas(tuple(sorted(leaves))))

    def surplus(self):
        """Least surplus up to two. Three denotes infeasibility within that budget."""
        base = self.direct(self.full)
        if self.root(base):
            return 0
        splits = [(support, self.full ^ support, self.signal(support)) for support in self.supports]
        if self.merged(base) or any(self.root((*self.direct(rest), h, h)) for _, rest, h in splits):
            return 1

        for support, rest, h in splits:
            if self.root((*self.direct(rest), h, h, h)) or self.merged((*self.direct(rest), h, h)):
                return 2
            for other in self.supports:
                if not other & support:
                    j = self.signal(other)
                    if self.root((*self.direct(rest ^ other), h, h, j, j)):
                        return 2
            for second_inputs in subsets(rest):
                writer_tokens = tuple(sorted((*self.direct(second_inputs), h)))
                outside = self.direct(rest ^ second_inputs)
                if any(self.root((*outside, h, j, j)) for j in formulas(writer_tokens)):
                    return 2
        return 3


def isolated_orbit_state(orbit, vertices):
    from replay import problem

    incidences, _, witnesses, _ = problem(orbit)
    selected = tuple(sorted(vertices))
    if len(set(selected)) != len(selected) or any(v < 1 or v == 13 or v > 25 for v in selected):
        raise ValueError("use distinct active input indices from 1–25, excluding 13")
    truth = set(incidences)
    edges = [(a, b) for a, b in combinations(range(len(selected)), 2)
             if ((1 << selected[a]) | (1 << selected[b])) in truth]
    restricted = [sum(1 << i for i, v in enumerate(selected) if w >> v & 1) for w in witnesses]
    return State(len(selected), edges, restricted)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("orbit", type=int)
    parser.add_argument("vertices", type=int, nargs="+")
    args = parser.parse_args()
    if not 2 <= len(args.vertices) <= 7:
        parser.error("check between two and seven vertices per bounded run")
    state = isolated_orbit_state(args.orbit, args.vertices)
    value = state.surplus()
    print(f"orbit {args.orbit}; vertices {sorted(args.vertices)}; "
          f"truncated surplus {value}; formula cache {formulas.cache_info()}")


if __name__ == "__main__":
    main()
