"""Replay every final LRAT refutation against its original raw DIMACS."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ORDER17 = HERE.parent.parent


def check_branch(archive, row, output, checker):
    key = tuple(str(row[field]) for field in ("a", "case", "b"))
    stem = archive / ("case-" + "-".join(key))
    compact = output / stem.name / "reduced"
    raw = output / stem.name / "raw"
    env = os.environ.copy()
    env["PYTHONPATH"] = os.pathsep.join(map(str, (ORDER17 / "hosted", ORDER17)))

    def run(*command):
        process = subprocess.run(command, env=env, capture_output=True, text=True)
        if process.returncode:
            raise ValueError(f"{key}: {process.stdout}{process.stderr}")
        return process.stdout.strip()

    run(sys.executable, str(HERE / "compact_rup.py"), str(stem.with_suffix(".cnf.gz")),
        str(stem.with_suffix(".lrat.gz")), str(compact), "--trim-hints", "--split-threshold", "2048")
    run(sys.executable, str(HERE / "lift_core.py"), *key, str(compact), str(raw), "--full")
    cnf, lrat = raw / "core.cnf", raw / "core.lrat"
    digest = hashlib.sha256(cnf.read_bytes()).hexdigest()
    if digest != row["raw_sha256"]:
        raise ValueError(f"{key}: original CNF hash differs from the checked ledger")
    result = run(str(checker), "--sparse", str(cnf), str(lrat))
    if "c VERIFIED" not in result:
        raise ValueError(f"{key}: no successful Lean replay verdict")
    return {
        "key": list(key),
        "raw_sha256": digest,
        "transported_lrat_sha256": hashlib.sha256(lrat.read_bytes()).hexdigest(),
        "result": result,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path, help="directory holding the eight downloaded shard directories")
    parser.add_argument("output", type=Path, help="scratch directory for transported proofs")
    parser.add_argument("checker", type=Path, help="compiled VerifyFinalLRAT executable")
    args = parser.parse_args()
    rows = []
    for shard in range(8):
        directory = args.archives / f"order17-ledger-shard-{shard}"
        rows.extend((directory, json.loads(line))
                    for line in (directory / "results.jsonl").read_text().splitlines())
    expected = {
        (r["a"], r["case"], r["b"]): r["raw_sha256"]
        for r in json.loads((HERE / "stage3-exits.json").read_text())
    }
    actual = {(r["a"], r["case"], r["b"]): r["raw_sha256"] for _, r in rows}
    if len(rows) != 16 or actual != expected:
        raise ValueError("archive keys and original hashes must match the final ledger")
    with ThreadPoolExecutor(2) as pool:
        futures = [
            pool.submit(check_branch, directory, row, args.output, args.checker.resolve())
            for directory, row in rows
        ]
        for future in futures:
            print(json.dumps(future.result()), flush=True)


if __name__ == "__main__":
    main()
