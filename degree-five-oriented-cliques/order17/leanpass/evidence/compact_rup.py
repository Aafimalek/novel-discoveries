"""Extract a pure-RUP dependency core from an archived order-17 LRAT.

Identifiers in the output are consecutive. Literal numbers are preserved
so the selected input clauses can be matched back to their original CNF.
"""

import argparse
import gzip
import json
from pathlib import Path


def open_text(path):
    return gzip.open(path, "rt") if path.suffix == ".gz" else path.open()


def read_cnf(path):
    with open_text(path) as stream:
        p, cnf, nvar, size = stream.readline().split()
        if (p, cnf) != ("p", "cnf"):
            raise ValueError("invalid DIMACS header")
        clauses = []
        for line in stream:
            lits = list(map(int, line.split()))
            if not lits or lits[-1] != 0 or 0 in lits[:-1]:
                raise ValueError("invalid DIMACS clause")
            clauses.append(lits[:-1])
        if len(clauses) != int(size):
            raise ValueError("wrong DIMACS clause count")
        return int(nvar), clauses


def used_hints(target, hints, clause_at):
    """Keep only the propagation chain that reaches the actual conflict."""
    assignment = {-literal: None for literal in target}
    dependencies = {}
    for i, id_ in enumerate(hints):
        clause = clause_at(id_)
        if any(literal in assignment for literal in clause):
            continue
        remaining = {literal for literal in clause if -literal not in assignment}
        if len(remaining) > 1:
            raise ValueError(f"non-unit RUP hint {id_}")
        dependencies[i] = {
            assignment[-literal] for literal in clause
            if assignment.get(-literal) is not None
        }
        if remaining:
            unit, = remaining
            assignment[unit] = i
            continue
        used = set()
        todo = [i]
        while todo:
            index = todo.pop()
            if index not in used:
                used.add(index)
                todo.extend(dependencies[index])
        return [hints[i] for i in sorted(used)]
    raise ValueError("RUP hint list never reached a conflict")


def dependency_core(path, input_clauses, trim_hints=False):
    clauses = len(input_clauses)
    steps = {}
    with open_text(path) as stream:
        for line in stream:
            tokens = line.split()
            if tokens[1] == "d":
                continue
            id_, *values = map(int, tokens)
            pivot = values.index(0)
            clause, hints = values[:pivot], values[pivot + 1:-1]
            if values[-1] != 0 or id_ in steps or id_ <= clauses or not hints:
                raise ValueError(f"invalid addition {id_}")
            if any(not 0 < h < id_ for h in hints):
                raise ValueError(f"expected positive earlier RUP hints for {id_}")
            steps[id_] = (clause, hints)
            if not clause:
                break
        else:
            raise ValueError("no empty clause")

    todo = [id_]
    initial = set()
    used = set()
    while todo:
        id_ = todo.pop()
        if id_ <= clauses:
            initial.add(id_)
        elif id_ not in used:
            used.add(id_)
            clause, hints = steps[id_]
            if trim_hints:
                hints = used_hints(
                    clause, hints,
                    lambda h: input_clauses[h - 1] if h <= clauses else steps[h][0],
                )
                steps[id_] = (clause, hints)
            todo.extend(hints)
    return sorted(initial), [(id_, *steps[id_]) for id_ in sorted(used)]


def split_step(target, hints, know_clause, emit):
    # Against the negation of target, a derived unit u is represented
    # by target ∨ u. Each such auxiliary clause receives its own RUP proof.
    assignment = {-lit: None for lit in target}
    for id_ in hints:
        clause = know_clause(id_)
        if any(lit in assignment for lit in clause):
            raise ValueError(f"already satisfied RUP hint {id_}")
        remaining = [lit for lit in clause if -lit not in assignment]
        deps = list(dict.fromkeys(
            assignment[-lit] for lit in clause
            if assignment.get(-lit) is not None
        ))
        if not remaining:
            return emit(target, [*deps, id_])
        if len(remaining) != 1:
            raise ValueError(f"non-unit RUP hint {id_}")
        unit, = remaining
        assignment[unit] = emit([*target, unit], [*deps, id_])
    raise ValueError("RUP hint list never reached a conflict")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("lrat", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--keep-input", action="store_true",
                        help="keep all original clause IDs and only trim LRAT actions")
    parser.add_argument("--split-threshold", type=int, default=256,
                        help="split RUP hints longer than this into separate steps")
    parser.add_argument("--trim-hints", action="store_true",
                        help="remove unused unit propagation hints before extracting")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)

    nvar, clauses = read_cnf(args.cnf)
    initial, steps = dependency_core(args.lrat, clauses, args.trim_hints)
    if args.keep_input:
        initial = list(range(1, len(clauses) + 1))
    selected = [clauses[id_ - 1] for id_ in initial]
    ids = {id_: i for i, id_ in enumerate(initial, 1)}
    with (args.out / "core.cnf").open("w", newline="\n") as output:
        print("p cnf", nvar, len(selected), file=output)
        for clause in selected:
            print(*clause, 0, file=output)
    with (args.out / "core.lrat").open("w", newline="\n") as output:
        known = list(selected)

        def emit(clause, hints):
            known.append(clause)
            id_ = len(known)
            print(id_, *clause, 0, *hints, 0, file=output)
            return id_

        for id_, clause, hints in steps:
            hints = [ids[h] for h in hints]
            if len(hints) > args.split_threshold and not args.keep_input:
                ids[id_] = split_step(clause, hints, lambda h: known[h - 1], emit)
            else:
                ids[id_] = emit(clause, hints)
    (args.out / "input-ids.json").write_text(json.dumps(initial) + "\n", newline="\n")
    print(f"Selected {len(initial)} input clauses and {len(known) - len(initial)} RUP additions")


if __name__ == "__main__":
    main()
