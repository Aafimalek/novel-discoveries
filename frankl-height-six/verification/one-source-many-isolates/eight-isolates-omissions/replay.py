"""Exact finite checks for the eight-isolate omission bound."""

from itertools import combinations


def rank(k):
    return sorted(sum(1 << i for i in s) for s in combinations(range(8), k))


triples, fours, fives = map(rank, (3, 4, 5))
shadow = {t: frozenset(q for q in fours if t & q == t) for t in triples}

colex_shadow = set()
colex = [0]
for f in fives[:5]:
    colex_shadow.update(q for q in fours if q & f == q)
    colex.append(len(colex_shadow))
assert colex == [0, 5, 9, 12, 14, 15]


def five_triple_shadows(chosen, remaining, covered):
    if len(chosen) == 5:
        yield covered
    else:
        for i, t in enumerate(remaining):
            enlarged = covered | shadow[t]
            if len(enlarged) <= 16:
                yield from five_triple_shadows(chosen + (t,), remaining[i + 1:], enlarged)


# Symmetry allows a designated triple to be the first triple, {0,1,2}.
first, *tail = triples
all_small = list(five_triple_shadows((first,), tail, shadow[first]))
assert len(all_small) == 15
assert all(len(rows) == 15 for rows in all_small)
unique = set(all_small)
assert len(unique) == 3
def incidence_upper(rows, d):
    degrees = sorted((len(shadow[t] & rows) for t in triples), reverse=True)
    return sum(degrees[:d])


for rows in unique:
    assert incidence_upper(rows, 11) < 45
    for extra in set(fours) - rows:
        assert incidence_upper(rows | {extra}, 10) < 48

# Over-approximate possible counts. d counts omitted triples, a fours, b fives.
minimum = {}
for c in (0, 1):
    for t in range(5):
        scores = []
        for a in range(max(colex[t], 10 * c), 27):
            for b in range(5 * c, a + 1):
                for d in range(max((3 * a + 4) // 5, 10 * c), 27 - a - b - c):
                    for e in range(min(t, d) + 1):
                        scores.append(40 - 8 * e - 2 * b - 4 * c - 2 * (t - e))
        if scores:
            minimum[c, t] = min(scores)
assert minimum == {
    (0, 0): 20, (0, 1): 12, (0, 2): 4, (0, 3): 4, (0, 4): 2,
    (1, 0): 26, (1, 1): 18, (1, 2): 10,
}
print("15 five-triple selections, 3 shadows; five exceptions impossible.")
print("Score minima:", minimum)
