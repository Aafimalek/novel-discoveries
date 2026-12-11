"""Transport an extracted RUP refutation through the recorded unit prepass."""

import argparse
import hashlib
import json
from pathlib import Path

from compact_rup import read_cnf
from hosted import dimacs, simplify, verify_units
from surplus import model
from surplus_cnf import encode


def transport(a, case, b, core, output, *, full=False, raw_output=None):
    symbols, original = encode(model(a, case, b, 1, True))
    return transport_formula(symbols, original, core, output, full=full, raw_output=raw_output)


def transport_formula(symbols, original, core, output, *, full=False, raw_output=None):
    units, conflict, reduced = simplify(original)
    verify_units(original, units, conflict)
    nvar, compact = read_cnf(core / "core.cnf")
    selected = json.loads((core / "input-ids.json").read_text())
    source = original if conflict is not None else reduced
    if len(compact) != len(selected) or any(
        tuple(clause) != tuple(source[id_ - 1]) for clause, id_ in zip(compact, selected)
    ):
        raise ValueError("compact input clauses differ from regenerated input")
    if nvar != len(symbols):
        raise ValueError("unexpected variable bound")

    history = {l: (index, id_) for index, (l, id_) in enumerate(units)}
    wanted = {tuple(clause) for clause in compact}
    origins = {}
    for id_, clause in enumerate(original, 1):
        if conflict is None and any(l in history for l in clause):
            continue
        normal = tuple(l for l in clause if -l not in history) if conflict is None else tuple(clause)
        if normal in wanted:
            origins.setdefault(normal, id_)
    if set(origins) != wanted:
        raise ValueError("missing an original clause")

    def needed(id_, surviving):
        return list(dict.fromkeys(-l for l in original[id_ - 1] if l not in surviving))

    todo = [l for clause, id_ in origins.items() for l in needed(id_, clause)]
    learned = {}
    while todo:
        l = todo.pop()
        if l in learned:
            continue
        index, id_ = history[l]
        learned[l] = (index, id_)
        todo.extend(needed(id_, [l]))

    originals = sorted(set(origins.values()) | {id_ for _, id_ in learned.values()})
    source_ids = {id_: id_ if full else i for i, id_ in enumerate(originals, 1)}
    formula = original if full else [original[id_ - 1] for id_ in originals]
    unit_ids = {}
    compact_ids = {}
    output.mkdir(parents=True, exist_ok=True)
    (output / "core.cnf").write_text(dimacs(symbols, formula), newline="\n")

    next_id = len(formula) + 1
    with (output / "core.lrat").open("w", newline="\n") as stream:
        def emit(clause, hints):
            nonlocal next_id
            id_ = next_id
            print(id_, *clause, 0, *hints, 0, file=stream)
            next_id += 1
            return id_

        for l, (_, id_) in sorted(learned.items(), key=lambda entry: entry[1][0]):
            hints = [unit_ids[u] for u in needed(id_, [l])]
            unit_ids[l] = emit([l], [*hints, source_ids[id_]])
        for i, clause in enumerate(compact, 1):
            id_ = origins[tuple(clause)]
            hints = [unit_ids[u] for u in needed(id_, clause)]
            if hints:
                compact_ids[i] = emit(clause, [*hints, source_ids[id_]])
            else:
                compact_ids[i] = source_ids[id_]
        for line in (core / "core.lrat").read_text().splitlines():
            id_, *fields = map(int, line.split())
            end = fields.index(0)
            clause, hints = fields[:end], fields[end + 1:-1]
            compact_ids[id_] = emit(clause, [compact_ids[h] for h in hints])
    (output / "input-ids.json").write_text(json.dumps(originals) + "\n", newline="\n")
    raw_bytes = dimacs(symbols, original).encode()
    digest = hashlib.sha256(raw_bytes).hexdigest()
    if raw_output is not None:
        raw_output.write_bytes(raw_bytes)
    print(f"Transported to {len(formula)} raw clauses, {next_id - 1 - len(formula)} additions")
    print(f"{digest}  regenerated-original.cnf")
    return digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("case", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("core", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--full", action="store_true",
                        help="emit the complete regenerated raw CNF")
    args = parser.parse_args()
    transport(args.a, args.case, args.b, args.core, args.output, full=args.full)


if __name__ == "__main__":
    main()
