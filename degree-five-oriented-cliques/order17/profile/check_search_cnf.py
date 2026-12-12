"""Check DIMACS order, polarity and numbering against archived search generation."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "order17" / d) for d in ("leanpass/evidence", "hosted", ".")]
from cases import cases
from strong import make
from surplus_cnf import encode


def compare(stream, key, source):
    symbols, clauses = encode(source)
    digest = hashlib.sha256()

    def check(line, expected):
        got = stream.readline().rstrip(b"\r\n")
        if got != expected:
            raise ValueError(f"{key} line {line}: {got[:160]!r} != {expected[:160]!r}")
        digest.update(got + b"\n")

    check(1, f"p cnf {len(symbols)} {len(clauses)}".encode())
    for i, clause in enumerate(clauses, 2):
        check(i, " ".join(map(str, [*clause, 0])).encode())
    print(f"{key} {len(clauses)} clauses SHA-256 {digest.hexdigest()}", flush=True)
    return digest.digest()


def main():
    rows = json.loads((ROOT / "order17/close/case-evidence.json").read_bytes())["strong"]
    digest = hashlib.sha256()
    cmd = ["lean", "--run", "order17/profile/ExportSearch.lean"]
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, cwd=ROOT) as proc:
        try:
            for s, i in sorted(rows):
                source = make(s, list(cases(s))[i], 1)
                digest.update(compare(proc.stdout, ("strong", s, i), source))
            if proc.stdout.read(1) or proc.wait() != 0:
                raise ValueError("unexpected output or failed Lean export")
        except BaseException:
            proc.kill()
            raise
    print(f"Matched {len(rows)} strengthened formulas, SHA-256 of ordered binary digests {digest.hexdigest()}")


if __name__ == "__main__":
    main()
