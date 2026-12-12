"""Kernel-check the original DIMACS for the pilot and cube ledger entries."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_kernel_blocks import check
from lift_core import transport_formula
from split import split_input
from surplus import model
from surplus_cnf import encode

HERE = Path(__file__).resolve().parent
ORDER17 = HERE.parent.parent


def digest(path):
    with gzip.open(path, "rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def key(row, fields):
    return tuple(row[field] for field in fields)


def entries(stage, shard, archive):
    pilot = stage == "pilot"
    fields = ("a", "case", "b") if pilot else ("a", "case", "b", "cube")
    jobs = ORDER17 / ("hosted/hard-jobs.txt" if pilot else "hard/split-jobs.txt")
    count = 8 if pilot else 13
    if not 0 <= shard < count:
        raise ValueError("shard index out of range")
    keys = [tuple(map(int, ln.split())) for ln in jobs.read_text().splitlines()][shard::count]
    rows = [json.loads(ln) for ln in (archive / "results.jsonl").read_text().splitlines()]
    if [key(r, fields) for r in rows] != keys:
        raise ValueError("archive shard keys or ordering differ")
    ledger = json.loads((ORDER17 / "close/case-evidence.json").read_text())
    records = {key(r, fields): r for r in ledger["first" if pilot else "second"]}
    result = [(key(r, fields), r) for r in rows if r["result"] == "unsat_lrat_checked"]
    if {k for k, _ in result} != set(keys).intersection(records):
        raise ValueError("certificate keys differ from the checked ledger")
    return [(k, row, records[k]) for k, row in result]


def verify(stage, branch, row, record, archive, scratch):
    stem = archive / ("case-" + "-".join(map(str, branch)))
    cnf = stem.with_suffix(".cnf.gz")
    proof = stem.with_suffix(".lrat.gz")
    if digest(cnf) != record["input_sha256"] or row["input_sha256"] != record["input_sha256"]:
        raise ValueError(f"archived input hash differs for {branch}")
    proof_hash = digest(proof)
    if "proof_sha256" in record and record["proof_sha256"] != proof_hash:
        raise ValueError(f"archived proof hash differs for {branch}")
    print(f"{proof_hash}  {proof.name} (decompressed)", flush=True)
    with TemporaryDirectory(dir=scratch) as tmp:
        core = Path(tmp) / "compact"
        dest = Path(tmp) / "original"
        subprocess.run([sys.executable, str(HERE / "compact_rup.py"),
                        str(cnf), str(proof), str(core), "--trim-hints", "--split-threshold", "2048"],
                       check=True)
        source = model(*branch, 1, True) if stage == "pilot" else split_input(*branch)
        symbols, clauses = encode(source)
        raw = dest / "complete.cnf"
        raw_hash = transport_formula(symbols, clauses, core, dest, raw_output=raw)
        if raw_hash != row["raw_sha256"] or raw_hash != record.get("raw_sha256", raw_hash):
            raise ValueError(f"regenerated formula hash differs for {branch}")
        del symbols, clauses, source
        name = f"{stage}_" + "_".join(map(str, branch))
        check(dest / "core.cnf", dest / "core.lrat", name, 3000, raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("pilot", "cube"))
    parser.add_argument("shard", type=int)
    parser.add_argument("archive", type=Path)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--branch", help="verify a single named branch from the given shard")
    args = parser.parse_args()
    args.scratch.mkdir(parents=True, exist_ok=True)
    rows = entries(args.stage, args.shard, args.archive)
    if args.branch:
        rows = [r for r in rows if args.stage + "_" + "_".join(map(str, r[0])) == args.branch]
        if len(rows) != 1:
            parser.error("branch missing from shard")
    for branch, row, record in rows:
        verify(args.stage, branch, row, record, args.archive, args.scratch)
    print(f"Kernel-checked {len(rows)} complete {args.stage} formulas in shard {args.shard}")


if __name__ == "__main__":
    main()
