"""Recompute the paper's integer bounds using direct finite enumeration."""

from itertools import combinations_with_replacement


def pairs(n):
    return n * (n - 1) // 2


def fiber_cap(k, block_size):
    support = k + 1 - block_size
    return 1 + support + pairs(support)


def component_edge_cap(n, degree=None):
    maximum = 0
    # Every ordered component-size list arises by cutting a row of n vertices.
    for cuts in range(1 << (n - 1)):
        if cuts.bit_count() < 4:
            continue
        boundaries = [0] + [i for i in range(1, n) if cuts & (1 << (i - 1))] + [n]
        sizes = [end - start for start, end in zip(boundaries, boundaries[1:])]
        bounds = [pairs(s) if degree is None else min(pairs(s), degree * s // 2)
                  for s in sizes]
        maximum = max(maximum, sum(bounds))
    return maximum


initial = [max(r for r in range(2, k + 1) if 3 * k <= fiber_cap(k, r))
           for k in range(9, 14)]
assert initial == [3, 3, 4, 5, 5]
print("Initial maximum block sizes:", initial)

for k, r, published in [(9, 3, 5), (10, 3, 8), (11, 4, 5), (12, 5, 2)]:
    partners = k - 3 - 2 * (r - 2)
    groups = min(d for d in range(1, k) if d * (r - 1) >= partners)
    lower = min(w for w in range(pairs(k) + 1) if w * r >= groups * (k - 2))
    assert lower == published and 3 * k + lower > fiber_cap(k, r)
    print(f"Incidence k={k}, size={r}: W>={lower}")

for k in range(9, 14):
    assert 3 * k + pairs(k - 2) > fiber_cap(k, 2)
print("All-pair contradiction for each k=9,10,11,12,13")

assert [component_edge_cap(h) for h in (8, 9)] == [6, 10]
assert [component_edge_cap(h, 3) for h in (8, 9, 10)] == [6, 7, 9]

for k, r, published in [(12, 4, 14), (13, 5, 21), (13, 4, 18)]:
    h = k - r
    edge_cap = component_edge_cap(h)
    lower = pairs(k)
    for by_center in combinations_with_replacement(range(edge_cap + 1), r):
        total = sum(by_center)
        if total > edge_cap:
            continue
        left = pairs(h) - total
        outside_blocks = len(range(0, left, pairs(r)))
        lower = min(lower, (r - 2) * h - sum(by_center[:-2]) + outside_blocks)
    assert lower >= published > fiber_cap(k, r) - 3 * k
    print(f"Large-block k={k}, size={r}: W>={lower}, upper={fiber_cap(k, r) - 3 * k}")

for k, published_t, published_edges in [(11, 16, 11), (12, 17, 10), (13, 18, 10)]:
    max_away = fiber_cap(k, 3) - 3 * k
    feasible_t = [t for t in range(1, pairs(k) // 3 + 1)
                  if 18 * t * t <= 3 * k * t * (2 * t + max_away - pairs(k - 2))]
    minimum_t = min(feasible_t)
    degree_sum = min(s for s in range(3 * k) if s * k >= 9 * minimum_t)
    link_edges = degree_sum - 3
    capped_edges = component_edge_cap(k - 3, 3)
    assert minimum_t == published_t and link_edges == published_edges
    assert link_edges > capped_edges and 2 ** (4 + 1) < 3 * k
    print(f"Triples k={k}: t>={minimum_t}, edges>={link_edges}>{capped_edges}")

print("All independently enumerated paper arithmetic checks passed.")
