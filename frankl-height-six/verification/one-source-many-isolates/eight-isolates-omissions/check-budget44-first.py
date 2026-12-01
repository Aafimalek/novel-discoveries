"""Check the first budget-44 projection batch and its sole nonempty refinement."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import json
import re

here = Path(__file__).resolve().parent


def load(name, expected):
    data = (here / name).read_bytes().replace(b"\r\n", b"\n")
    assert sha256(data).hexdigest() == expected
    print(f"{expected}  {name} (LF)")
    return json.loads(data)


def shapes(report):
    by_upper = defaultdict(set)
    for row, fives, six, alpha, margin in report["open_cases"]:
        assert tuple(row[k] for k in ("t", "a", "b", "c", "e")) == (3, 16, 7, 1, 3)
        assert (alpha, margin) == (3, -2)
        by_upper[row["raw"], tuple(row["exceptional"]), tuple(fives), six].add(row["d"])
    return by_upper


old = load("refined-43-3-16.json", "51c9a8b2c1329f090ee085666825cd9219064df629b892b7ffcfa2c3d60b0946")
new = load("refined-44-3-16.json", "b6a485398ed02b3fb8a60ee60b55ac73a2480ff85166e64d227f14c5bf190019")
before, after = shapes(old), shapes(new)
assert len(before) == len(after) == 6 and before.keys() == after.keys()
assert all(before[k] == set(range(16, 20)) and after[k] == set(range(16, 21)) for k in before)

journal = (here / "budget44-first.log").read_text()
parts = re.split(r"^Group (\d+),(\d+):[^\n]*\n", journal, flags=re.M)
reported = {}
for t, a, block in zip(parts[1::3], parts[2::3], parts[3::3], strict=True):
    assert "Projection exit 0\n" in block and "Refinement exit 0\n" in block
    reported[int(t), int(a)] = int(re.search(r"^open_cases: (\d+)$", block, re.M)[1])
expected = {(2, a): 0 for a in range(16, 20)}
expected.update({(3, a): 0 for a in range(12, 16)})
expected.update({(4, a): 0 for a in range(14, 17)})
expected[3, 16] = 30
assert reported == expected and len(new["open_cases"]) == 30
print("11 empty groups; all 30 remaining rows share six already excluded upper patterns.")
