"""Check the rank-capacity exclusion for all 360 budget-43 (3,17) rows."""
from collections import Counter
from functools import cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json

here = Path(__file__).resolve().parent
spec = spec_from_file_location("helper", here / "exclude-batch-forty-two.py")
helper = module_from_spec(spec)
spec.loader.exec_module(helper)
name = here / "refined-43-3-17.json"
data = name.read_bytes().replace(b"\r\n", b"\n")
digest = sha256(data).hexdigest()
assert digest == "f829461fc984735d3000db7677fdd3420fca5bf7f1ae871146d37acc56a96b94"
print(f"{digest}  {name.name} (LF)")
refined = json.loads(data)
assert refined["projected_cases"] == 5985 and refined["feasible_five_six_choices"] == 1764
rows = refined["open_cases"]
assert Counter(row["d"] for row, *_ in rows) == {17: 90, 18: 270}
low = [q for q in range(256) if q.bit_count() <= 4]


@cache
def chain_bounds(known):
    result = helper.independent_heights(known)
    helper.compare_reference(known, result)
    return result


bound = {4: Counter(), 5: Counter()}
for row, holes5, hole6, alpha, margin in rows:
    assert tuple(row[k] for k in ("t", "a", "b", "c", "e")) == (3, 17, 7, 1, 3)
    assert (alpha, margin) == (3, -2)
    exceptional = set(row["exceptional"])
    known = helper.known_traces(row, holes5, hole6)
    assert len(exceptional) == 3
    assert all(t.bit_count() == 3 and not any(t & f == t for f in known if f.bit_count() == 4)
               for t in exceptional)
    h = chain_bounds(frozenset(known))
    for L in bound:
        max_fives = 5 - L
        total = L + 1 + max_fives
        for q in low:
            joins = {q | t for t in exceptional if q & t != q}
            if any(r.bit_count() >= 6 or h[r] >= 4 for r in joins):
                continue
            if sum(r.bit_count() == 5 for r in joins) > max_fives:
                continue
            total += 0 if h[q] >= 6 else 1 if h[q] == 5 else L + 1 if h[q] == 4 else 1 << L
        assert total < 219 - 43
        bound[L][total] += 1
print(f"All 360 rows excluded; capacities {bound}.")
