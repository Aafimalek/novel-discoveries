"""Prepare a non-unit input, replay it, and prove the indexed Lean formula unsatisfiable."""

import argparse
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from check_ledger_keys import expected, ORDER
from link_ledger import check as link

EVIDENCE = ORDER / "leanpass/evidence"
sys.path[:0] = list(map(str, (EVIDENCE, ORDER / "hosted", ORDER / "hard", ORDER)))
from cases import cases
from check_earlier_archive import digest
from check_kernel_blocks import check as replay
from hosted import dimacs, simplify
from lift_core import transport_formula
from solve import make as base_model
from split import split_input
from strong import make as strong_model
from surplus import model
from surplus_cnf import encode


def branch_record(stage, key):
    if stage == "final":
        records = json.loads((EVIDENCE / "stage3-exits.json").read_bytes())
    else:
        evidence = json.loads((ORDER / "close/case-evidence.json").read_bytes())
        records = evidence["first" if stage == "pilot" else "second"]
    fields = ("a", "case", "b", "cube")[:len(key)]
    record, = (r for r in records if tuple(r[f] for f in fields) == key)
    idx = sorted(expected()).index((key, stage))
    with Path(__file__).with_name("verified-archives.tsv").open(newline="") as stream:
        row, = (item for item in csv.DictReader(stream, delimiter="\t")
                if int(item["index"]) == idx and item["stage"] == stage)
    for name, column in (("raw_sha256", "raw_sha256"), ("input_sha256", "input_sha256"),
                         ("proof_sha256", "lrat_sha256")):
        if record.setdefault(name, row[column]) != row[column]:
            raise ValueError(f"archive digest mismatch for {key} {name}")
    return record, fields


def inputs(stage, key, dest, archive, regenerate=False):
    record = None
    if stage in ("base", "strong"):
        side, idx = key
        source = (base_model if stage == "base" else strong_model)(side, list(cases(side))[idx], 1)
    elif stage in ("pilot", "cube", "final") and (archive is not None or regenerate):
        record, fields = branch_record(stage, key)
        source = split_input(*key) if stage == "cube" else model(*key, 1, True)
    else:
        raise ValueError(f"missing archive or unsupported stage {stage}")

    if record is None or regenerate:
        symbols, original = encode(source)
        units, conflict, reduced = simplify(original)
        cnf, proof = dest / "input.cnf", dest / "search.lrat"
        cnf.write_bytes(dimacs(symbols, original if conflict is not None else reduced).encode())
        if record and hashlib.sha256(cnf.read_bytes()).hexdigest() != record["input_sha256"]:
            raise ValueError(f"regenerated solver input hash differs for {key}")
        if conflict is None:
            options = [] if record else ["--plain"]
            run = subprocess.run(["cadical", *options, "--lrat", "--no-binary", "-q", cnf, proof])
            if run.returncode != 20:
                raise ValueError(f"CaDiCaL returned {run.returncode} for {key}")
        else:
            hints = [cid for _, cid in units] + [conflict]
            proof.write_bytes((" ".join(map(str, [len(original)+1, 0, *hints, 0])) + "\n").encode())
        for path in (cnf, proof):
            with path.open("rb") as stream:
                print(hashlib.file_digest(stream, "sha256").hexdigest(), path.name, flush=True)
        return symbols, original, cnf, proof, record["raw_sha256"] if record else None

    row, = (r for r in map(json.loads, (archive / "results.jsonl").read_text().splitlines())
            if tuple(r[f] for f in fields) == key)
    stem = archive / ("case-" + "-".join(map(str, key)))
    cnf, proof = stem.with_suffix(".cnf.gz"), stem.with_suffix(".lrat.gz")
    if not (row["result"] == "unsat_lrat_checked" and
            digest(cnf) == row["input_sha256"] == record["input_sha256"]):
        raise ValueError(f"input hash or result differs for {key}")
    proof_hash = digest(proof)
    print(proof_hash, proof.name, "(decompressed)", flush=True)
    if any(r.get("proof_sha256", proof_hash) != proof_hash for r in (row, record)):
        raise ValueError(f"proof hash differs for {key}")
    if record.get("raw_sha256", row["raw_sha256"]) != row["raw_sha256"]:
        raise ValueError(f"raw hash differs for {key}")
    return (*encode(source), cnf, proof, row["raw_sha256"])


def prepare(index, build, archive=None, regenerate=False):
    key, stage = sorted(expected())[index]
    dest = build / f"input{index}"
    dest.mkdir(parents=True, exist_ok=True)
    print(f"Preparing index {index} {stage} {key}", flush=True)
    symbols, original, cnf, proof, wanted = inputs(stage, key, dest, archive, regenerate)
    core, raw = dest / "compact", dest / "complete.cnf"
    subprocess.run([sys.executable, EVIDENCE / "compact_rup.py", cnf, proof, core,
                    "--trim-hints", "--split-threshold", "2048"], check=True)
    actual = transport_formula(symbols, original, core, dest, raw_output=raw)
    if wanted is not None and actual != wanted:
        raise ValueError(f"regenerated CNF hash differs for {key}")
    return dest


def run(index, build, archive=None, share=None, regenerate=False):
    dest = prepare(index, build, archive, regenerate)
    proof = f"inputProof{index}"
    raw = dest / "complete.cnf"
    lrat = dest / "core.lrat"
    ids = json.loads((dest / "input-ids.json").read_bytes())
    count = 0
    with lrat.open() as stream:
        for line in stream:
            ident, literal, _ = line.split(maxsplit=2)
            count += 1
    if not count or literal != "0" or int(ident) != len(ids) + count:
        raise ValueError("expected consecutive compact additions ending with the empty clause")
    size = 3000
    def replay_task():
        replay(dest / "core.cnf", lrat, proof, size, raw, build)

    module = f"Order17_{proof}_Block{(count-1)//size}"
    link(index, raw, ids, module, proof, int(ident), build, share=share, replay_task=replay_task)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path)
    parser.add_argument("indices", nargs="+", type=int)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--archive", type=Path)
    source.add_argument("--regenerate", action="store_true",
                        help="re-solve archived cases after checking the recorded input hashes")
    parser.add_argument("--prepare-only", action="store_true")
    args = parser.parse_args()
    first = None
    for index in args.indices:
        if not 0 <= index < 299:
            parser.error("ledger index out of range")
        if args.prepare_only:
            prepare(index, args.dest, args.archive, args.regenerate)
            continue
        stage = sorted(expected())[index][1]
        share = (first, 272) if first is not None and stage in ("base", "strong") else None
        run(index, args.dest, args.archive, share, args.regenerate)
        if first is None and stage in ("base", "strong"):
            first = index


if __name__ == "__main__":
    main()
