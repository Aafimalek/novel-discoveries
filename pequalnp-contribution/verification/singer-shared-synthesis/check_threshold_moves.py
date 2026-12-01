#!/usr/bin/env python3
"""Compare the compressed Singer recurrence with explicit exhaustive game moves."""

from argparse import ArgumentParser
from collections import defaultdict
from functools import cache
from itertools import combinations, product
from pathlib import Path
import subprocess


def fixtures():
    all_edges = list(product(range(3), repeat=2))
    for bits in range(1 << len(all_edges)):
        edges = [edge for i, edge in enumerate(all_edges) if bits >> i & 1]
        yield (3, 3, 2, 0, 0, edges)
        yield (3, 3, bits % 3, 63, 21, edges)
    complete = list(product(range(4), repeat=2))
    cycle = [(i, (i + j) % 4) for i, j in product(range(4), range(2))]
    broom = [(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 2)]
    for edges, mode, (first, second) in product(
        (complete, cycle, broom), range(3), ((0, 0), (255, 255), (83, 166))
    ):
        yield (4, 4, mode, first, second, edges)


def subsets(items):
    for size in range(len(items) + 1):
        yield from map(frozenset, combinations(sorted(items), size))


def compare(left, right, edges, rows):
    n = left + right
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(left + v)
        adj[left + v].add(u)

    @cache
    def connected_parts(state):
        parts = []
        rest = set(state)
        while rest:
            todo = [rest.pop()]
            part = set(todo)
            while todo:
                fresh = adj[todo.pop()] & rest
                todo.extend(fresh)
                rest.difference_update(fresh)
                part.update(fresh)
            parts.append(frozenset(part))
        return parts

    connected = [s for s in subsets(frozenset(range(n))) if len(connected_parts(s)) == 1]
    if set(rows) != set(connected):
        raise ValueError("game control emitted the wrong connected states")

    @cache
    def free_value(state):
        return max((exact_value(s) for s in connected if s <= state), default=0)

    @cache
    def exact_value(state):
        terminal, local, _ = rows[state]
        if terminal != any(len(adj[v] & state) == len(state) - 1 for v in state):
            raise ValueError("game control disagrees on star status")
        if terminal:
            return local
        classes = defaultdict(set)
        for v in state:
            neighbours = adj[v] & state
            if len(neighbours) == 1:
                classes[next(iter(neighbours))].add(v)
        moves = {}
        for leaves in classes.values():
            for deleted in subsets(leaves):
                if deleted:
                    moves[deleted] = leaves - deleted
        for v in state:
            moves.setdefault(frozenset((v,)), set())
        responses = (
            max(free_value(state - deleted - rest) for rest in subsets(extra))
            for deleted, extra in moves.items()
        )
        return max(local, 1 + min(responses))

    high = 0
    for state in connected:
        reference = free_value(state)
        if rows[state][2] != reference:
            raise ValueError(f"compressed value disagrees on {sorted(state)}: {rows[state][2]} vs {reference}")
        high += reference >= 4
    return len(connected), high


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("control", type=Path)
    args = parser.parse_args()
    cases = list(fixtures())
    inputs = []
    for left, right, mode, first, second, edges in cases:
        inputs.append(" ".join(map(str, (left, right, len(edges), mode, first, second))))
        inputs.extend(f"{u} {v}" for u, v in edges)
    proc = subprocess.run([args.control.resolve()], input="\n".join(inputs) + "\n",
                          capture_output=True, text=True, check=True, timeout=20)
    outputs = proc.stdout.split("end\n")
    assert len(outputs) == len(cases) + 1 and outputs[-1] == ""
    states = high = 0
    for (left, right, _, _, _, edges), output in zip(cases, outputs[:-1], strict=True):
        rows = {}
        for line in output.splitlines():
            mask, terminal, local, value = map(int, line.split())
            state = frozenset(i for i in range(left + right) if mask >> i & 1)
            assert state not in rows and terminal in (0, 1) and 0 <= local <= 3
            rows[state] = terminal, local, value
        total, reaches_four = compare(left, right, edges, rows)
        states += total
        high += reaches_four
    assert high > 0
    print(f"{len(cases)} profiles, {states} connected states, {high} reaching threshold four.")
    print("Independent enumeration agrees with all compressed Singer game values.")


if __name__ == "__main__":
    main()
