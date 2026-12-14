"""Check DIMACS order, polarity and numbering against archived search generation."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "order17" / d) for d in ("leanpass/evidence", "hosted", "hard", ".")]
from cases import cases
from strong import make
from surplus import model
from split import split_input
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
    ledger = json.loads((ROOT / "order17/close/case-evidence.json").read_bytes())
    stage = sys.argv[1] if len(sys.argv) > 1 else "strong"
    if stage == "strong":
        rows = ledger["strong"]
    elif stage == "surplus":
        final = json.loads((ROOT / "order17/leanpass/evidence/stage3-exits.json").read_bytes())
        rows = [(r["a"], r["case"], r["b"]) for r in ledger["first"] + final]
    elif stage == "cube":
        rows = [(r["a"], r["case"], r["b"], r["cube"]) for r in ledger["second"]]
    else:
        raise ValueError(stage)
    digest = hashlib.sha256()
    cmd = ["lean", "--run", "order17/profile/ExportSearch.lean", stage]
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, cwd=ROOT) as proc:
        try:
            for key in sorted(rows):
                s, i = key[:2]
                if stage == "strong":
                    source = make(s, list(cases(s))[i], 1)
                elif stage == "cube":
                    source = split_input(*key)
                else:
                    source = model(*key, 1, True)
                digest.update(compare(proc.stdout, (stage, *key), source))
            if proc.stdout.read(1) or proc.wait() != 0:
                raise ValueError("unexpected output or failed Lean export")
        except BaseException:
            proc.kill()
            raise
    print(f"Matched {len(rows)} {stage} formulas, SHA-256 of ordered binary digests {digest.hexdigest()}")


if __name__ == "__main__":
    main()
