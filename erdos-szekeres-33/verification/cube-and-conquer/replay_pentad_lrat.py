#!/usr/bin/env python3
"""Replay the pentad packet conflicts with the pinned original LRAT checker."""
import argparse
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import resource
import subprocess
import tempfile

from verify_pentad import CANONICAL, extract, sha, verify

CHECKER_SHA = "e9a774c0a87e01c072a507366adf5a95a02a2fca277822f0a2c6ade653787a14"
MEMORY_LIMIT = 2_500_000 * 1024


def run_batch(directory, manifest, checker, out, seconds, bits):
    cube = next(cube for cube in manifest["cubes"] if cube["bits"] == bits)
    recorded = 0
    with (out / f"cube-{bits}.jsonl").open("x", encoding="ascii", newline="\n") as receipt:
        for number, leaf in enumerate(cube["leaves"], 1):
            if leaf["rup_hints"] is None:
                continue
            with tempfile.TemporaryDirectory(dir=out) as tmp:
                artifact = Path(tmp) / "leaf"
                with redirect_stdout(StringIO()):
                    extract(directory, manifest, bits, number, artifact)
                formula = artifact / "leaf.cnf"
                certificate = artifact / "leaf.lrat"
                proc = subprocess.run(["nice", "-n", "10", checker, "leaf.cnf", "leaf.lrat"],
                                      cwd=artifact, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                      text=True, timeout=seconds, check=False)
                if proc.returncode != 0 or "c VERIFIED" not in proc.stdout.splitlines():
                    raise RuntimeError(f"lrat-check rejected {bits}:{number}: {proc.stdout}")
                data = {
                    "root": bits,
                    "leaf": number,
                    "path": leaf["path"],
                    "root_cnf_sha256": cube["cnf_sha256"],
                    "leaf_cnf_sha256": sha(formula.read_bytes()),
                    "leaf_lrat_sha256": sha(certificate.read_bytes()),
                    "checker_sha256": CHECKER_SHA,
                    "lrat": certificate.read_text(encoding="ascii"),
                    "exit": proc.returncode,
                    "checker_log": proc.stdout.splitlines(),
                }
                receipt.write(json.dumps(data, separators=(",", ":")) + "\n")
                receipt.flush()
                recorded += 1
    print(f"{bits}: original lrat-check verified {recorded} leaves", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    parser.add_argument("pentad_directory", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--seconds", type=int, choices=range(1, 61), default=15, metavar="1..60")
    parser.add_argument("--roots", nargs="+", choices=CANONICAL, default=CANONICAL)
    args = parser.parse_args()
    checker = args.checker.resolve()
    if sha(checker.read_bytes()) != CHECKER_SHA:
        raise ValueError("unexpected lrat-check binary")
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_LIMIT, MEMORY_LIMIT))
    directory = args.pentad_directory.resolve()
    manifest = verify(args.target, directory)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    for bits in args.roots:
        run_batch(directory, manifest, checker, out, args.seconds, bits)


if __name__ == "__main__":
    main()
