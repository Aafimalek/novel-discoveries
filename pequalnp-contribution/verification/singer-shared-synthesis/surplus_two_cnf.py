#!/usr/bin/env python3
"""Export a local two-output circuit CNF without the fanout classification."""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path

from surplus_two import isolated_orbit_state


def encode(state, gates):
    clauses = []
    next_variable = 1

    def fresh(count):
        nonlocal next_variable
        variables = tuple(range(next_variable, next_variable + count))
        next_variable += count
        return variables

    def select(width):
        variables = fresh(width)
        clauses.append(variables)
        clauses.extend((-a, -b) for a, b in combinations(variables, 2))
        return variables

    def mux(selectors, sources, value):
        for selector, source in zip(selectors, sources):
            clauses.extend(((-selector, -source, value), (-selector, source, -value)))

    kinds = fresh(gates)
    parent_selectors = [(select(state.n + i), select(state.n + i)) for i in range(gates)]
    for left, right in parent_selectors:
        clauses.extend((-left[i], -right[j]) for i in range(len(left)) for j in range(i))
    output_selectors = [select(state.n + gates), select(state.n + gates)]

    for row in range(state.w2.bit_length()):
        sources = fresh(state.n + gates)
        clauses.extend((wire if value >> row & 1 else -wire,) for wire, value in zip(sources, state.leaves))
        for i, (kind, parents) in enumerate(zip(kinds, parent_selectors)):
            a, b = fresh(2)
            output = sources[state.n + i]
            mux(parents[0], sources, a)
            mux(parents[1], sources, b)
            for is_and, av, bv in product((False, True), repeat=3):
                result = (av and bv) if is_and else (av or bv)
                clauses.append((-kind if is_and else kind, -a if av else a, -b if bv else b,
                                output if result else -output))
        first, second = fresh(2)
        mux(output_selectors[0], sources, first)
        mux(output_selectors[1], sources, second)
        if state.graph_rows >> row & 1:
            if state.target >> row & 1:
                clauses.extend(((first,), (second,)))
            else:
                clauses.append((-first, -second))
        elif 1 << row == state.w1:
            clauses.append((-second,))
        else:
            clauses.append((-first,))

    body = "".join(" ".join(map(str, clause)) + " 0\n" for clause in clauses)
    return f"p cnf {next_variable - 1} {len(clauses)}\n{body}".encode("ascii")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("orbit", type=int)
    p.add_argument("gates", type=int)
    p.add_argument("cnf", type=Path)
    p.add_argument("vertices", type=int, nargs="+")
    args = p.parse_args()
    if args.gates < 0:
        p.error("gate budget must be nonnegative")
    state = isolated_orbit_state(args.orbit, args.vertices)
    cnf = encode(state, args.gates)
    args.cnf.write_bytes(cnf)
    print(f"orbit {args.orbit}; {args.gates} gates; points {sorted(args.vertices)}; "
          f"{cnf.splitlines()[0].decode()}; SHA-256 {sha256(cnf).hexdigest()}")
