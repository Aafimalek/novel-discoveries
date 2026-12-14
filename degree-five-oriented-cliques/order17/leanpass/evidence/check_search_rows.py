"""Regenerate LRAT for the original base and strengthened search formulas."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from cases import cases
from check_kernel_blocks import check
from hosted import dimacs, simplify
from lift_core import transport_formula
from solve import make as base_model
from strong import make as strong_model
from surplus_cnf import encode

HERE = Path(__file__).resolve().parent


def search_rows():
    ledger = json.loads((HERE.parents[1] / "close/case-evidence.json").read_text())
    for stage, size in (("base", 37), ("strong", 18)):
        rows = [tuple(key) for key in ledger[stage]]
        if len(rows) != size or len(set(rows)) != size:
            raise ValueError(f"wrong {stage} manifest size")
        for side, idx in rows:
            yield stage, side, idx


def verify(stage, side, idx, case, dest):
    symbols, original = encode((base_model if stage == "base" else strong_model)(side, case, 1))
    units, conflict, reduced = simplify(original)
    cnf = dest / "input.cnf"
    proof = dest / "search.lrat"
    cnf.write_bytes(dimacs(symbols, original if conflict is not None else reduced).encode())
    if conflict is not None:
        hints = [cid for _, cid in units] + [conflict]
        proof.write_text(" ".join(map(str, [len(original) + 1, 0, *hints, 0])) + "\n", newline="\n")
    else:
        run = subprocess.run(["cadical", "--plain", "--lrat", "--no-binary", "-q", str(cnf), str(proof)])
        if run.returncode != 20:
            raise ValueError(f"CaDiCaL returned {run.returncode} for {(stage, side, idx)}")
    del units, reduced
    for path in (cnf, proof):
        with path.open("rb") as stream:
            print(f"{hashlib.file_digest(stream, 'sha256').hexdigest()}  {path.name}", flush=True)
    core = dest / "compact"
    subprocess.run([sys.executable, str(HERE / "compact_rup.py"), str(cnf), str(proof), str(core),
                    "--trim-hints", "--split-threshold", "2048"], check=True)
    raw_dir = dest / "original"
    raw = raw_dir / "complete.cnf"
    transport_formula(symbols, original, core, raw_dir, raw_output=raw)
    del symbols, original
    check(raw_dir / "core.cnf", raw_dir / "core.lrat", f"{stage}_{side}_{idx}", 750, raw)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("shard", type=int)
    p.add_argument("shards", type=int)
    p.add_argument("scratch", type=Path)
    args = p.parse_args()
    if not 0 <= args.shard < args.shards:
        p.error("invalid shard")
    tables = {s: list(cases(s)) for s in (1, 2)}
    args.scratch.mkdir(parents=True, exist_ok=True)
    for stage, side, idx in list(search_rows())[args.shard::args.shards]:
        print(f"Checking {stage} row {(side, idx)}", flush=True)
        with TemporaryDirectory(dir=args.scratch) as tmp:
            verify(stage, side, idx, tables[side][idx], Path(tmp))


if __name__ == "__main__":
    main()
