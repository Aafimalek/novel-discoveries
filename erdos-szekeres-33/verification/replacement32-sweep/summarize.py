"""Summarize a sweep.sh result file: summarize.py deleteD.jsonl

Checks that each of the 528 slices (i < j in 0..32) appears exactly once and
reports how many were UNSAT with both DRAT-trim and lrat-check accepting.
"""
import collections
import hashlib
import json
import sys

path = sys.argv[1]
rows = [json.loads(l) for l in open(path, encoding="utf-8")]
keys = [r["slice"] for r in rows]
d = {k.split("-")[0] for k in keys}
assert len(d) == 1, d
d = d.pop()
want = {f"{d}-{i}-{j}" for i in range(33) for j in range(i + 1, 33)}
dup = [k for k, c in collections.Counter(keys).items() if c > 1]
missing = sorted(want - set(keys))
extra = sorted(set(keys) - want)
status = collections.Counter((r.get("kissat_exit"), r.get("checked")) for r in rows)
secs = [r["seconds"] for r in rows if "seconds" in r]
print("file sha256", hashlib.sha256(open(path, "rb").read()).hexdigest())
print("deletion", d, "rows", len(rows), "expected", len(want))
print("duplicates", dup, "missing", len(missing), "extra", extra)
for (k, c), n in sorted(status.items(), key=str):
    print(f"kissat_exit={k} checked={c}: {n}")
if secs:
    print("solver seconds: total %.1f max %.2f" % (sum(secs), max(secs)))
not_closed = [r["slice"] for r in rows if r.get("checked") != "both"]
print("not closed:", not_closed)
