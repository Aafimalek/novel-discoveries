"""Check the mandatory join charge in the three unbounded (4,18) rows."""
import hashlib
import itertools
import json
from pathlib import Path
import sys

path = Path(sys.argv[1])
data = path.read_bytes().replace(b"\r\n", b"\n")
print(f"{hashlib.sha256(data).hexdigest()}  {path.name} (LF)")
remaining = []
for row, holes5, hole6, alpha, margin in json.loads(data)["open_cases"]:
    if (row["t"], row["e"], alpha, row["b"], row["c"]) != (4, 4, 4, 6, 0):
        continue
    assert (row["a"], row["d"], hole6, margin) == (18, 20, None, -4)
    assert len(holes5) == 6
    repeated = row["exceptional"]
    assert len(set(repeated)) == 4 and all(t.bit_count() == 3 for t in repeated)
    joins = {t | u for t, u in itertools.combinations(repeated, 2)}
    positive = sorted((j, j.bit_count()) for j in joins if 5 <= j.bit_count() <= 7)
    charge = sum(2 * rank - 8 for j, rank in positive)
    assert len(positive) == 3 and charge == 8 > -margin
    remaining.append(row["raw"])
    print(f'{row["raw"]}: mandatory joins {positive}; charge {charge} > slack {-margin}')
assert remaining == ["114383678121719", "18014656207778031", "18300323345002735"]
