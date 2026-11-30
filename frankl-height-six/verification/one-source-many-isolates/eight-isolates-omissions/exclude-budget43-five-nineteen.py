"""Verify all budget-43 (5,19) equality cases by exact join and slice capacity."""
from collections import Counter
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
import json
from pathlib import Path


here = Path(__file__).resolve().parent
spec = spec_from_file_location("two_sixes", here / "check-budget43-two-sixes.py")
two_sixes = module_from_spec(spec)
spec.loader.exec_module(two_sixes)
input_path = here / "refined-43-5-19.json"
data = input_path.read_bytes()
digest = sha256(data.replace(b"\r\n", b"\n")).hexdigest()
assert digest == "663cba5c36179d4635a2533f13eeace7efb0958c4dd88ce5ec5c146d2562884b"
print(f"{digest}  {input_path.name} (LF)")
report = json.loads(data)
assert (report["projected_cases"], report["feasible_five_six_choices"]) == (4, 14)
assert len(report["open_cases"]) == 12

ranks = [[q for q in range(256) if q.bit_count() == i] for i in range(9)]
capacities = Counter()
for row, holes5, hole6, alpha, margin in report["open_cases"]:
    assert (row["t"], row["a"], row["d"], row["b"], row["c"]) == (5, 19, 18, 6, 0)
    assert (hole6, alpha, margin) == (None, 3, 0)
    holes4 = {q for i, q in enumerate(ranks[4]) if int(row["raw"]) >> i & 1}
    assert len(holes4) == 19 and len(set(holes5)) == 6
    assert all(f in ranks[5] and sum(q & f == q for q in holes4) >= 4 for f in holes5)
    exceptional = tuple(q for q in ranks[3] if all(q & f != q for f in set(ranks[4]) - holes4))
    assert len(exceptional) == 5 and list(exceptional) == row["exceptional"]
    present5 = set(ranks[5]) - set(holes5)
    present = {q for rank in ranks[4:] for q in rank} - holes4 - set(holes5)

    def compatible(traces):
        return all(not any((t | u) & f == t | u for f in present5)
                   for t, u in combinations(traces, 2))

    assert all(not compatible(traces) for traces in combinations(exceptional, 4))
    repeat_groups = [traces for traces in combinations(exceptional, 3) if compatible(traces)]
    assert len(repeat_groups) == 1
    height = two_sixes.heights_by_successor(present)
    assert height == two_sixes.heights_by_chains(present)
    for repeats in repeat_groups:
        cap = 5
        for q in (q for rank in ranks[:5] for q in rank):
            joins = {q | t for t in repeats if q & t != q}
            if any(r.bit_count() >= 5 or height[r] >= 4 for r in joins):
                continue
            cap += 0 if height[q] >= 6 else 1 if height[q] == 5 else 5 if height[q] == 4 else 16
        capacities[cap] += 1

assert capacities == {48: 12} and max(capacities) < 219 - 43
print("12 equality cases: every permitted repeat set forces avoiding capacity at most 48.")
