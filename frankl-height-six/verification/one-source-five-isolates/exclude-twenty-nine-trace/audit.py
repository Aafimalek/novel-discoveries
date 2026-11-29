#!/usr/bin/env python3
"""Diagnostic enumeration; the written proof works for arbitrary L."""
def disjoint_blocks(bits):
    """Unordered tuples of nonempty disjoint blocks using a subset of bits."""
    if not bits:
        yield ()
        return
    head, tail = bits[0], bits[1:]
    for blocks in disjoint_blocks(tail):
        yield blocks                        # head unused
        yield (head,) + blocks              # head in a new block
        for i, block in enumerate(blocks):  # head joins a block
            yield blocks[:i] + (head | block,) + blocks[i+1:]

total = 0
for L in range(1, 6):
    fam = []
    for U in range(1 << L):
        for blocks in disjoint_blocks([1 << j for j in range(L) if U & (1 << j)]):
            F = tuple(sorted([U, *(U ^ block for block in blocks)]))
            assert all(a | b in F for a in F for b in F)
            fam.append(F)
    assert len(set(fam)) == len(fam)
    sharp = 0
    for F in fam:
        for K in fam:
            rhs = max(1, len(F) + len(K) - L - 1)
            joins = len({a | b for a in F for b in K})
            assert joins >= rhs, (L, F, K)
            sharp += joins == rhs
    assert sharp > 0
    total += len(fam)**2
    print(f'L={L}: {len(fam)} families, {len(fam)**2} ordered pairs, {sharp} equalities')
assert total == 478555, total
print(f'{total} ordered pairs passed')
