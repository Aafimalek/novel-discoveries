"""Compare exported Lean indices with the full computational ledger."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ORDER = HERE.parent


def expected():
    records = json.loads((ORDER / "close/case-evidence.json").read_bytes())
    final = json.loads((ORDER / "leanpass/evidence/stage3-exits.json").read_bytes())
    for stage in ("unit", "base", "strong"):
        for s, idx in records[stage]:
            yield (s, idx), stage
    for idx in (6, 7, 19):
        yield (1, idx), "base"
    for stage, rows in (("pilot", records["first"]), ("cube", records["second"]), ("final", final)):
        for row in rows:
            key = row["a"], row["case"], row["b"]
            yield (key + (row["cube"],) if stage == "cube" else key), stage


def check(path):
    jobs = sorted(expected())
    if len(jobs) != 299 or len({k for k, _ in jobs}) != 299:
        raise ValueError("unexpected or duplicated computational ledger entries")
    rows = path.read_text(encoding="utf-8").splitlines()
    if len(rows) != len(jobs):
        raise ValueError("wrong number of exported entries")
    for i, ((key, stage), actual) in enumerate(zip(jobs, rows)):
        wanted = " ".join(map(str, [i, stage, *key]))
        if wanted != actual:
            raise ValueError(f"expected {wanted}, got {actual}")
    normalized = ("\n".join(rows) + "\n").encode()
    print(f"Matched {len(jobs)} ordered indices", dict(Counter(s for _, s in jobs)))
    print(hashlib.sha256(normalized).hexdigest(), path.name)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
