#!/usr/bin/env python3
"""Check exact weighted rank margins on order ideals of two rails."""

from functools import cache
from itertools import combinations_with_replacement
import json


class Branch:
    def __init__(self, prefix, left, right, cross):
        self.prefix = prefix
        self.left, self.right = left, right
        self.labels = prefix + left + right
        self.cross = cross
        self.predecessors = {v: {u} if index else set()
                             for rail in (prefix, left, right)
                             for index, v in enumerate(rail)
                             for u in (rail[index - 1],)}
        for rail in (left, right):
            if rail:
                self.predecessors[rail[0]].add(prefix[-1])
        for u, v in cross:
            self.predecessors[v].add(u)
        for k in self.labels:
            for v in self.labels:
                if k in self.predecessors[v]:
                    self.predecessors[v].update(self.predecessors[k])
        assert all(v not in self.predecessors[v] for v in self.labels)
        self.require = [
            [max((k + 1 for k, u in enumerate(other) if u in self.predecessors[v]), default=0)
             for v in rail]
            for rail, other in ((left, right), (right, left))
        ]

    def minimum(self, coefficients):
        """Minimum weighted rank in the full branch including its fixed prefix."""
        h = len(self.prefix)
        initial = sum(rank * coefficients.get(v, 0) for rank, v in enumerate(self.prefix, 1))

        @cache
        def from_ideal(i, j):
            if i == len(self.left) and j == len(self.right):
                return 0
            rank = h + i + j + 1
            candidates = []
            if i < len(self.left) and self.require[0][i] <= j:
                candidates.append(rank * coefficients.get(self.left[i], 0) + from_ideal(i + 1, j))
            if j < len(self.right) and self.require[1][j] <= i:
                candidates.append(rank * coefficients.get(self.right[j], 0) + from_ideal(i, j + 1))
            return min(candidates)

        return initial + from_ideal(0, 0)

    def credit(self, u, v):
        p = self.predecessors[u] | {u}
        q = self.predecessors[v] | {v}
        if u in q or v in p:
            return len(p) + len(q)
        return min(len(p), len(q)) + len(p | q)

    def incomparable_heads(self):
        for i, x in enumerate(self.left):
            for j, y in enumerate(self.right):
                if x in self.predecessors[y] or y in self.predecessors[x]:
                    continue
                low = set(self.prefix + self.left[:i] + self.right[:j])
                if not all(self.predecessors[v] <= low for v in low):
                    continue
                maxima = sorted(low - set().union(*(self.predecessors[v] for v in low)))
                assert 1 <= len(maxima) <= 2
                A = next((k - j for k, v in enumerate(self.right)
                          if x in self.predecessors[v]), len(self.right) - j)
                B = next((k - i for k, v in enumerate(self.left)
                          if y in self.predecessors[v]), len(self.left) - i)
                assert A > 0 and B > 0
                yield i, j, x, y, maxima, A, B

    def check_heads(self):
        for i, j, x, y, maxima, A, B in self.incomparable_heads():
            h = len(self.prefix)
            C = h + i + j + 1
            independent = max(self.credit(u, v) for u, v in combinations_with_replacement(maxima, 2))
            margins = []
            for u, v in combinations_with_replacement(maxima, 2):
                coeff = {x: -B, y: -A, u: A + B}
                coeff[v] = coeff.get(v, 0) + A + B
                margins.append((self.minimum(coeff), u, v))
            margin, u, v = max(margins)
            yield {"heads": [i, j], "increments": [A, B], "anchors": [u, v],
                   "separate_margin": (A + B) * (independent - C) - A * B,
                   "joint_margin": margin}


def all_orders(branch, seen=()):
    pending = set(branch.labels) - set(seen)
    if not pending:
        yield seen
    for v in sorted(pending):
        if branch.predecessors[v] <= set(seen):
            yield from all_orders(branch, seen + (v,))


def replay_fixture(name, branch):
    extensions = [
        {v: rank for rank, v in enumerate(order, 1)}
        for order in all_orders(branch)
    ]
    checked = 0
    failures = 0
    for i, j, x, y, maxima, A, B in branch.incomparable_heads():
        C = len(branch.prefix) + i + j + 1
        for a, b in combinations_with_replacement(maxima, 2):
            anchor = branch.credit(a, b)
            for p, q in [(0, 1), (1, 0), (1, 1), (B, A), (2, 3), (7, 1)]:
                coeff = {x: -p, y: -q, a: p + q}
                coeff[b] = coeff.get(b, 0) + p + q
                minimum = min(sum(coeff[v] * order[v] for v in coeff) for order in extensions)
                assert minimum == branch.minimum(coeff)
                assert minimum == (p + q) * (anchor - C) - max(p * A, q * B)
                checked += 1
        report = next(r for r in branch.check_heads() if r["heads"] == [i, j])
        assert report["joint_margin"] == report["separate_margin"]
        failures += report["joint_margin"] < 0
    print(json.dumps({"shape": name, "extensions": len(extensions), "checked_margins": checked,
                      "failing_heads": failures}, sort_keys=True))


def main():
    prefix = ("b", "p")
    X = tuple(f"x{i}" for i in range(6))
    Y = tuple(f"y{i}" for i in range(6))
    replay_fixture("disjoint-six-six", Branch(prefix, X, Y, ()))
    replay_fixture("downset-credit-example", Branch(prefix, X, Y, (
        ("y0", "x1"), ("y0", "x4"), ("y1", "x0"), ("y1", "x1")
    )))
    replay_fixture("bidirectional-crosses", Branch(prefix, X, Y, (
        ("x0", "y2"), ("y0", "x2"), ("x2", "y4"), ("y2", "x4")
    )))


if __name__ == "__main__":
    main()
