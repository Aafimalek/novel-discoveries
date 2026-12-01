"""Audit the incidence and score counts in the budget-44 present-four cut."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path

POINTS = frozenset(range(8))
RANKS = [{frozenset(t) for t in combinations(range(8), k)} for k in range(9)]


def replacements(four):
    return {f for f in RANKS[4] if len(f & four) == 3}


a = frozenset(range(4))
holes4 = replacements(a)
holes5 = {f for f in RANKS[5] if a <= f}
assert (len(holes4), len(holes5)) == (16, 4)
assert max(len(holes4 & replacements(q)) for q in RANKS[4] - {a}) == 6
assert max(sum(f <= q for f in holes4) for q in RANKS[6]) == 8
assert max(sum(f <= q for f in holes5) for q in RANKS[6]) == 2
assert {sum(t <= q for q in holes4) for t in RANKS[3] if t <= a} == {4}
assert max(sum(t <= q for q in holes4) for t in RANKS[3] if not t <= a) == 2
assert max(sum(s | t <= q for q in RANKS[4]) for s, t in combinations(RANKS[3], 2)) == 1
assert min(sum(q <= t and not t <= a for t in RANKS[3]) for q in RANKS[2]) == 4
assert 4 * 4 + 2 * (19 - 4) < 48
assert (5 - 2) + (10 - 8) + 1 > 44 - (16 + 4 + 20)
assert 6 * 4 - 16 > 0 and 4 * 4 - 10 > 0
assert len(POINTS) == 8
print("Replacement overlap 6; internal six capacities 8 fours and 2 fives.")
print("The forced 48 incidences require 20 missing triples; a missing six exceeds the slack.")
print("At most one exceptional outside triple; both L=4 score margins are positive and increasing.")
print(f"{sha256(Path(__file__).read_bytes()).hexdigest()}  {Path(__file__).name}")
