#!/usr/bin/env python3
"""Cross-check six-vertex representatives with the separate projected-row engine."""

from functools import cache, lru_cache
from itertools import combinations
import sys

from replay import problem
import surplus_two as reference


reference.formulas = lru_cache(maxsize=20000)(reference.formulas.__wrapped__)


@cache
def accepting(tokens, positive):
    return tuple(table for table in reference.formulas(tokens) if table & positive == positive)


class ControlState(reference.State):
    @cache
    def compatible_root(self, leaves):
        for lhs, rhs in reference.halves(leaves):
            left = accepting(lhs, self.target)
            if left and any(self.compatible(a, b) for a in left for b in accepting(rhs, self.target)):
                return True
        return False

    def root(self, leaves):
        return self.compatible_root(tuple(sorted(leaves)))


def check(name):
    names = {
        "path": (692, (0, 0), 3),
        "cycle": (1880, (0, 0), 3),
        "claw-without-witnesses": (659, (0, 0), 2),
    }
    pairs = list(combinations(range(6), 2))
    if name == "claw-with-witnesses":
        labels = (1, 2, 4, 14, 15, 18)
        incidences, _, masks, _ = problem(0)
        witnesses = [sum(1 << i for i, v in enumerate(labels) if mask & (1 << v)) for mask in masks]
        edges = [(a, b) for a, b in pairs if ((1 << labels[a]) | (1 << labels[b])) in incidences]
        expected = 3
    else:
        code, witnesses, expected = names[name]
        edges = [pair for i, pair in enumerate(pairs) if code & (1 << i)]
    result = ControlState(6, edges, witnesses).surplus()
    if result != expected:
        raise ValueError(f"{name}: expected {expected}, got {result}")
    print(f"{name}: truncated surplus {result}; {reference.formulas.cache_info()}", flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check_six_vertex_controls.py CASE")
    check(sys.argv[1])
