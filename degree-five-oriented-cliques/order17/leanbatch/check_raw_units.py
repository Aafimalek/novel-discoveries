"""Check the original base DIMACS for every unit-refuted census row."""

import argparse
import hashlib
import json
from pathlib import Path

from cases import cases
from check_kernel_blocks import check
from rawcnf import encode
from replay_up import propagate
from solve import make
from trim_unit import dependencies


def dimacs(nvar, formula):
    return (f"p cnf {nvar} {len(formula)}\n" +
            "".join(" ".join(map(str, [*c, 0])) + "\n" for c in formula)).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shard", type=int)
    parser.add_argument("shards", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    keys = [tuple(map(int, x.split())) for x in Path(__file__).with_name("unit-keys.txt").read_text().splitlines()]
    if len(set(keys)) != 147 or len(keys) != 147 or not 0 <= args.shard < args.shards:
        raise ValueError("invalid unit ledger or shard")
    tables = {s: list(cases(s)) for s in (1, 2)}
    for s, idx in keys[args.shard::args.shards]:
        dest = args.output / f"unit-{s}-{idx}"
        dest.mkdir(parents=True, exist_ok=True)
        nvar, formula = encode(make(s, tables[s][idx], 1))
        history = propagate(formula)
        if history is None:
            raise ValueError(f"unit propagation did not refute row {(s,idx)}")
        hints = dependencies(formula, history)
        order = sorted(hints)
        numbering = {key: i for i, key in enumerate(order, 1)}
        cnf, lrat, raw = (dest / name for name in ("core.cnf", "core.lrat", "complete.cnf"))
        cnf.write_bytes(dimacs(nvar, [formula[k-1] for k in order]))
        raw_bytes = dimacs(nvar, formula)
        raw.write_bytes(raw_bytes)
        (dest / "input-ids.json").write_text(json.dumps(order))
        proof = [len(hints)+1, 0, *(numbering[k] for k in hints), 0]
        lrat.write_text(" ".join(map(str, proof)) + "\n", newline="\n")
        print(f"{hashlib.sha256(raw_bytes).hexdigest()}  {raw.name} (row {s},{idx})", flush=True)
        check(cnf, lrat, f"raw_unit_{s}_{idx}", 1, raw)


if __name__ == "__main__":
    main()
