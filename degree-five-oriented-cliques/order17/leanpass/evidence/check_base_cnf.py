"""Compare the full DIMACS emitted by the proved Lean compiler with archived base generation."""

import argparse
import hashlib
import subprocess

from cases import cases
from rawcnf import encode
from solve import make


def compare(stream, side, idx, row):
    nvar, formula = encode(make(side, row, 1))
    digest = hashlib.sha256()

    def match(expected, line):
        actual = stream.readline().removesuffix(b"\n").removesuffix(b"\r")
        if actual != expected:
            raise ValueError(f"base {(side, idx)} DIMACS line {line}: {actual[:160]!r} != {expected[:160]!r}")
        digest.update(expected + b"\n")

    match(f"p cnf {nvar} {len(formula)}".encode(), 1)
    for line, clause in enumerate(formula, 2):
        match(" ".join(map(str, [*clause, 0])).encode(), line)
    print(f"base {side} {idx}: {nvar} variables, {len(formula)} clauses, SHA-256 {digest.hexdigest()}", flush=True)
    return digest.digest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("row", type=int, nargs="*")
    args = p.parse_args()
    rows = [(s, i, r) for s in (1, 2) for i, r in enumerate(cases(s))]
    if args.row:
        rows = [r for r in rows if list(r[:2]) == args.row]
        if len(rows) != 1:
            p.error("expected a valid side and row")
    cmd = ["lean", "--run", "order17/leanpass/evidence/ExportBaseCNF.lean", *map(str, args.row)]
    digest = hashlib.sha256()
    with subprocess.Popen(cmd, stdout=subprocess.PIPE) as proc:
        try:
            for side, idx, row in rows:
                digest.update(compare(proc.stdout, side, idx, row))
            if proc.stdout.read(1) or proc.wait() != 0:
                raise ValueError("unexpected output or failed Lean export")
        except BaseException:
            proc.kill()
            raise
    print(f"Matched {len(rows)} complete base formulas, SHA-256 of ordered binary digests {digest.hexdigest()}")


if __name__ == "__main__":
    main()
