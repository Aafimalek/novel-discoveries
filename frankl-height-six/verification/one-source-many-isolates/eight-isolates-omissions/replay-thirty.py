"""Exact upper bounds on missing-triple incidences, eight isolates."""
from itertools import combinations


def rank(k):
    return sorted(sum(1 << i for i in s) for s in combinations(range(8), k))


triples, fours, fives = map(rank, (3, 4, 5))
shadow = {t: sum(1 << i for i, q in enumerate(fours) if t & q == t) for t in triples}
colex = [0]
rows = set()
for f in fives[:5]:
    rows.update(q for q in fours if q & f == q)
    colex.append(len(rows))
assert colex == [0, 5, 9, 12, 14, 15]


def shadows(t, cap):
    first, *tail = triples

    def extend(left, start, mask):
        if not left:
            yield mask
        else:
            for i in range(start, len(tail) - left + 1):
                enlarged = mask | shadow[tail[i]]
                if enlarged.bit_count() <= cap:
                    yield from extend(left - 1, i + 1, enlarged)

    return set(extend(t - 1, 0, shadow[first]))


def upper(t, a, d):
    maximum = 0
    for m in shadows(t, a):
        extras = [1 << i for i in range(len(fours)) if not m >> i & 1]
        for extra in combinations(extras, a - m.bit_count()):
            mask = m | sum(extra)
            degrees = sorted(((s & mask).bit_count() for s in shadow.values()), reverse=True)
            maximum = max(maximum, sum(degrees[:d]))
    return maximum


def residual(budget):
    for c in (0, 1):
        for t in range(5):
            for a in range(max(colex[t], 10*c), budget+1):
                for b in range(5*c, a+1):
                    for d in range(max((3*a+4)//5, 10*c), budget+1-a-b-c):
                        for e in range(min(t, d)+1):
                            if 40-8*e-2*b-4*c-2*(t-e) <= 0:
                                yield (t, a, d)


def run(budget):
    cases = sorted(set(residual(budget)) |
                   {(5, a, budget-a) for a in range(15, budget+1)
                    if a+(3*a+4)//5 <= budget})
    result = [(t, a, d, upper(t, a, d)) for t, a, d in cases]
    print(budget, result, flush=True)
    assert cases and all(value < 3*a for t, a, d, value in result)


if __name__ == "__main__":
    run(30)
