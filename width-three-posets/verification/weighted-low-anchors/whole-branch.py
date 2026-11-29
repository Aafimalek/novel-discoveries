#!/usr/bin/env python3
"""Exact whole-branch separation for optimally weighted low anchors."""
from fractions import Fraction
from functools import cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations_with_replacement
import json
from pathlib import Path


def branch_class():
    dependency = Path(__file__).resolve().parent.parent / "intertwined-joint-rank/replay.py"
    digest = "2de177bdb365465fa20bc6853733eb2c43971fe1b1b2d8f0124cd19a700ca64b"
    source = dependency.read_bytes().replace(b"\r\n", b"\n")
    assert sha256(source).hexdigest() == digest
    spec = spec_from_file_location("intertwined", dependency)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.Branch


def count_orders(branch):
    @cache
    def count(i, j):
        if i == len(branch.left) and j == len(branch.right):
            return 1
        return (
            (count(i + 1, j) if i < len(branch.left) and branch.require[0][i] <= j else 0)
            + (count(i, j + 1) if j < len(branch.right) and branch.require[1][j] <= i else 0)
        )
    return count(0, 0)


def compare(branch):
    critical = []
    check_count = 0
    min_weighted_slack = None
    for i, j, x, y, maxima, a, b in branch.incomparable_heads():
        check_count += 1
        cut_size = len(branch.prefix) + i + j
        d = [len(branch.predecessors[v]) + 1 for v in maxima]
        h = cut_size + 1 + Fraction(a * b, a + b)
        assert -branch.minimum({x: -b, y: -a}) == (a + b) * h
        if len(maxima) == 1:
            weighted = 2 * cut_size
            assert branch.minimum({maxima[0]: 1}) == cut_size
        else:
            alpha, beta = (cut_size - size for size in d)
            weighted = 2 * (cut_size - Fraction(alpha * beta, alpha + beta))
            coeff = {maxima[0]: beta, maxima[1]: alpha}
            assert 2 * branch.minimum(coeff) == (alpha + beta) * weighted
        assert h <= weighted
        slack = weighted - h
        min_weighted_slack = slack if min_weighted_slack is None else min(min_weighted_slack, slack)
        old = max(branch.credit(u, v) for u, v in combinations_with_replacement(maxima, 2))
        if old < h:
            critical.append((i, j, a, b, d, str(h), old, str(weighted)))
    assert critical == [(2, 3, 8, 9, [4, 6], "208/17", 12, "25/2")]
    return check_count, str(min_weighted_slack), critical[0]


def check_old_joint_failure(branch):
    # Every earlier anchor is dominated by a maximal low anchor. The orders
    # below fix the chosen anchor ranks and attain both possible head extremes.
    low_orders = {
        ("x1", "x1"): (("x0", "x1", "y0", "y1", "y2"), 8),
        ("x1", "y2"): (("x0", "x1", "y0", "y1", "y2"), 11),
        ("y2", "y2"): (("x0", "y0", "y1", "y2", "x1"), 12),
    }
    for (u, v), (low, bound) in low_orders.items():
        left, right = branch.left[2:], branch.right[3:]
        ranks = []
        for tail in (left + right, right + left):
            order = branch.prefix + low + tail
            assert set(order) == set(branch.labels) and len(order) == len(branch.labels)
            before = set()
            for node in order:
                assert branch.predecessors[node] <= before
                before.add(node)
            rank = {node: k for k, node in enumerate(order, 1)}
            assert rank[u] + rank[v] == bound
            ranks.append((rank["x2"], rank["y3"]))
        assert ranks == [(8, 17), (16, 8)]
        # The minimum over normalized head weights of the larger of the two
        # affine head bounds is their intersection, 208/17.
        assert Fraction(208, 17) > bound
    failed = [row for row in branch.check_heads() if row["joint_margin"] < 0]
    assert [(row["heads"], row["joint_margin"]) for row in failed] == [([2, 3], -4)]


def main():
    branch = branch_class()(
        ("b", "p"),
        tuple(f"x{k}" for k in range(11)),
        tuple(f"y{k}" for k in range(11)),
        (("x0", "y2"), ("x1", "y3"), ("y2", "x2")),
    )
    checks, min_slack, critical = compare(branch)
    check_old_joint_failure(branch)
    print(json.dumps({
        "extensions": count_orders(branch),
        "incomparable_candidate_cuts": checks,
        "min_weighted_slack": min_slack,
        "separating_cut": critical,
        "old_joint_numerator_margin": -4,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
