from itertools import combinations
from math import comb


def cyclic_chain_interiors(q, base):
    complement = tuple(i for i in range(q) if i not in base)
    d = len(complement)
    return [
        {
            base | frozenset(complement[(start + j) % d] for j in range(k))
            for k in range(1, d)
        }
        for start in range(d)
    ]


for q, max_holes in [(7, 3), (8, 4)]:
    triples = set(map(frozenset, combinations(range(q), 3)))
    for base in triples:
        interiors = cyclic_chain_interiors(q, base)
        assert len(interiors) == q - 3 > max_holes
        assert all({len(t) for t in chain} == set(range(4, q)) for chain in interiors)
        assert all(not (a & b) for a, b in combinations(interiors, 2))
    for k in range(3):
        for tiny in map(frozenset, combinations(range(q), k)):
            assert sum(tiny <= t for t in triples) > max_holes
    assert sum(comb(q, k) * (2*k - q) for k in range(q+1)) == 0

triples = list(map(frozenset, combinations(range(7), 3)))
disjoint = [(a, b) for a, b in combinations(triples, 2) if not (a & b)]
assert len(triples) == 35 and len(disjoint) == 70
assert all(sum(t in edge for edge in disjoint) == 4 for t in triples)
for u in map(frozenset, combinations(range(7), 6)):
    assert sum(a | b == u for a, b in disjoint) == 10

for s in range(36):
    for r in range(8):
        if 10*r >= max(0, 4*s - 70):
            assert s - 5*r <= 17
margins7 = [7*6 - 3*(m-t) - 5*t - 17 for m in range(5) for t in range(m+1)]
assert min(margins7) == 5  # The margin increases by 7-t per extra leaf.
assert all(4-p + 6 - comb(4-p, 2) >= 6 for p in range(1, 5))
assert 6*(5+1) - 21 == 15
assert 8*(4+1) - 4*4 == 24
for q in range(9, 65):  # Control for the standard unimodality argument.
    assert min(comb(q, k) for k in range(3, q-1)) == comb(q, 2)

print("Cyclic extensions, disjoint-triple counts, and score margins 5, 15, and 24 verified.")
