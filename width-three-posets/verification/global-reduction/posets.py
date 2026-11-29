"""Exhaustive generation of finite posets of width at most three, up to isomorphism.

A poset on {0..n-1} is a tuple `down` of bitmasks: bit j of down[i] is set iff j < i.
Every poset on n elements arises from one on n-1 elements by adding a maximal
element whose strict downset is an order ideal, and width <= 3 is hereditary, so
augmenting every isomorphism class on n-1 elements by every admissible ideal and
reducing to a canonical form yields every isomorphism class on n elements.

The canonical form is computed by colour refinement plus exhaustive
individualisation (no automorphism pruning), so it is exact, if slow.
"""
from itertools import combinations


def ups(down):
    n = len(down)
    up = [0] * n
    for i, d in enumerate(down):
        for j in range(n):
            if d >> j & 1:
                up[j] |= 1 << i
    return up


def bits(m):
    out = []
    while m:
        low = m & -m
        out.append(low.bit_length() - 1)
        m ^= low
    return out


def refine(colors, dn, up):
    n = len(colors)
    while True:
        sigs = [(colors[v], tuple(sorted(colors[j] for j in dn[v])),
                 tuple(sorted(colors[j] for j in up[v]))) for v in range(n)]
        order = {s: k for k, s in enumerate(sorted(set(sigs)))}
        new = [order[s] for s in sigs]
        if len(order) == len(set(colors)):
            return new
        colors = new


def canonical(down):
    n = len(down)
    dn = [bits(d) for d in down]
    upm = ups(down)
    up = [bits(u) for u in upm]
    best = None

    def leaf(colors):
        perm = colors  # old v -> new position colors[v]
        new = [0] * n
        for v in range(n):
            m = 0
            for j in dn[v]:
                m |= 1 << perm[j]
            new[perm[v]] = m
        return tuple(new)

    def search(colors):
        nonlocal best
        colors = refine(colors, dn, up)
        counts = {}
        for c in colors:
            counts[c] = counts.get(c, 0) + 1
        cells = [c for c in sorted(counts) if counts[c] > 1]
        if not cells:
            cert = leaf(colors)
            if best is None or cert < best:
                best = cert
            return
        c = cells[0]
        for v in range(n):
            if colors[v] == c:
                search([2 * col + (1 if col == c and u != v else 0)
                        for u, col in enumerate(colors)])

    search([0] * n)
    return best


def ideals(down, universe=None):
    """All down-closed subsets (as masks) of the poset restricted to `universe`."""
    n = len(down)
    if universe is None:
        universe = (1 << n) - 1
    seen = {0}
    frontier = [0]
    while frontier:
        nxt = []
        for I in frontier:
            for v in bits(universe & ~I):
                if down[v] & universe & ~I == 0:
                    J = I | (1 << v)
                    if J not in seen:
                        seen.add(J)
                        nxt.append(J)
        frontier = nxt
    return seen


def width_le(down, mask, w):
    """True iff the subposet on `mask` has no antichain of size w+1."""
    n = len(down)
    up = ups(down)
    els = bits(mask)
    comp = {v: down[v] | up[v] for v in els}
    for combo in combinations(els, w + 1):
        if all(not (comp[x] >> y & 1) for x, y in combinations(combo, 2)):
            return False
    return True


def generate(nmax, width=3):
    """Yield (n, list of canonical posets of width <= `width`) for n = 1..nmax."""
    level = {canonical((0,))}
    yield 1, sorted(level)
    for n in range(2, nmax + 1):
        nxt = set()
        for P in level:
            m = n - 1
            for I in ideals(P):
                rest = ((1 << m) - 1) & ~I
                if not width_le(P, rest, width - 1):
                    continue
                nxt.add(canonical(P + (I,)))
        level = nxt
        yield n, sorted(level)


if __name__ == "__main__":
    import sys, time
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    t0 = time.time()
    for n, ps in generate(nmax):
        print(n, len(ps), f"{time.time() - t0:.1f}s", flush=True)
