"""Check the arithmetic and colex instances used in the written KK argument."""
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json


here = Path(__file__).resolve().parent
inputs = here / "budget42-projection-groups.json"
data = inputs.read_bytes()
print(f"{sha256(data).hexdigest()}  {inputs.name}")
groups = {(t, a) for t, a, _ in json.loads(data)}
assert {(1, 14), (1, 15)} <= groups

# A bit mask orders fixed-cardinality subsets by increasing colex order.
fours = sorted(combinations(range(8), 4), key=lambda s: sum(1 << i for i in s))
for a in (14, 15):
    counts = [
        (alpha, b, c)
        for alpha, b, c in product(range(2), range(a + 1), range(2))
        if 40 - 6 * alpha - 2 - 2 * b - 4 * c <= 0
    ]
    shadow = {triple for four in fours[:a] for triple in combinations(four, 3)}
    assert shadow == set(combinations(range(6), 3))
    assert counts
    for alpha, b, c in counts:
        assert (alpha, c) == (1, 1) and b >= 14
        assert len(shadow) + 3 * b > 4 * a
    print(f"t=1 a={a}: colex shadow={len(shadow)}, valid (alpha,b,c)={counts}, "
          f"incidence upper={4*a}, lower at least {len(shadow) + 3*min(b for _, b, _ in counts)}")
