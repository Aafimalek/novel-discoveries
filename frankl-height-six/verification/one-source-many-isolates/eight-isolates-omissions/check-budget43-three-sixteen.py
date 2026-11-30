"""Check that the 43-budget (3,16) cases have exactly the already audited upper patterns."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import json

here = Path(__file__).resolve().parent


def load(name, digest):
    data = (here / name).read_bytes().replace(b"\r\n", b"\n")
    assert sha256(data).hexdigest() == digest
    print(f"{digest}  {name} (LF)")
    return json.loads(data)


def shapes(report):
    keys = defaultdict(set)
    for row, holes5, hole6, alpha, margin in report["open_cases"]:
        profile = tuple(row[q] for q in ("t", "a", "b", "c", "e"))
        assert profile == (3, 16, 7, 1, 3) and (alpha, margin) == (3, -2)
        key = row["raw"], tuple(row["exceptional"]), tuple(holes5), hole6
        keys[key].add(row["d"])
    return keys


base = load("refined-focus42.json", "53dcf89b685e5199c3ce1b3b4ab8119fe891a43bab98fb6957e440ee9493ba95")
current = load("refined-43-3-16.json", "51c9a8b2c1329f090ee085666825cd9219064df629b892b7ffcfa2c3d60b0946")
assert len(current["open_cases"]) == 24
old, new = shapes(base), shapes(current)
assert len(new) == 6 and old.keys() == new.keys()
assert all(old[k] == {16, 17, 18} and new[k] == {16, 17, 18, 19} for k in old)
print("All six upper-rank patterns match; the only extension is d=19 in each.")
