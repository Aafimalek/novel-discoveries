#!/usr/bin/env python3
"""Second flip atom and lazily generated shared-square support cuts.

Extends the 397-row ID0/m=9 occupancy relaxation by
  * a one-hot doubled second-flip atom z2 (e[z2]) with z1 <= z2 <= 262,
  * order-statistic hull rows tying z2 to the occupied noncentral boxes,
  * Tutte-barrier matching cuts at shift z2 (conditioned on e[z2]),
  * square-support cuts: at the pair (z1,z2), a slot v whose every signed
    square meets the set H of slots must have some slot of H occupied.
Every added row is necessary; see README section "Pair-square method".
"""
import argparse
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import lru_cache
import gzip
from hashlib import sha256
import importlib.util
from itertools import combinations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = ("nine149-wide-singleton-sieve-pilot/model-with-sieve.json",
         "90255c3fa55b6a444e3542e16d194fb4b4989c52d2aa781a1f069fbf3e4402c3")
SOURCE = ("nine149-wide-prefix-capacity-pilot/source-id000-m9.json",
          "0579f3860262c7b1a883f54f6760ff09798cb324427aa3d09623e83e8fa23881")
ARCHIVE = ("rounds-after-397.json.gz",
           "a3e093bbc414e67ca2ac028bdc03cba5ef4b9cf5b3a97c9d3b84054c8322c4b6")
CUTS = 451
Z2_MAX = 262  # 2*(438-307): the second largest noncentral magnitude is >= 307.
Z1_MIN = 4    # x1 >= 1 (separation from the empty sum); doubled z = 4*x.
GAP = 4       # x2 - x1 >= 1 (separation of {x1} and {x2}).
Z3_RANGE = (12, 402)  # even only: x3 >= 3; 4th largest noncentral magnitude >= 237.
KINDS = ('d1_cuts', 'd2_cuts', 'square_cuts', 'nogoods', 'd3_cuts')
STATIC = ("static-anchor-cuts.json.gz", "5b8a40b495ad01129c82303024fb759b1bf78a4b32c8edf29ca05585ac1aba15")


def pinned(path, digest):
    blob = Path(path).read_bytes()
    if sha256(blob).hexdigest() != digest:
        raise ValueError(f"unexpected SHA-256 for {path}")
    return blob


class Model:
    """Rebuild the exact 451-row model of shared-delta-multicut/replay.py."""

    def __init__(self, prior, static=True, third=False):
        m = json.loads(pinned(prior / MODEL[0], MODEL[1]))
        s = json.loads(pinned(prior / SOURCE[0], SOURCE[1]))
        self.m, self.s = m, s
        base = m['rows']
        upper = m['upper'][:]
        n = len(upper)
        cells = [tuple(c[:2]) for c in m['cells']]
        mass = [m['variables'].index(f'cell[{i}] mass') for i in range(len(cells))]
        assert all(upper[j] == 1 for j in mass)
        fixed_zero = {j for aa, b, _ in base if b == 0 and len(aa) == 1 for j, a in aa if a > 0}
        active = [i for i, j in enumerate(mass) if j not in fixed_zero]
        anchors = {k: tuple(sorted(int(x) * s['orient'][k] for x in v)) for k, v in s['ranges'].items()}
        S = anchors['1']
        A = [v for k, v in anchors.items() if k != '1']
        M0 = max(x[0] for x in A)
        M1 = max(x[1] for x in A)
        assert n == 560 and len(base) == 1703 and S == (433, 438) and (M0, M1) == (313, 318)
        tail = sorted((i for i in active if cells[i][1] > M1), key=lambda i: (cells[i][1], i))
        modes = [None, *tail]
        sel = {i: n + j for j, i in enumerate(modes)}
        upper += [1] * len(modes)
        rows = []

        def add(coeff, b, label):
            d = Counter()
            for j, a in coeff:
                d[j] += a
            rows.append([sorted([j, a] for j, a in d.items() if a), b, label])
        add([(j, 1) for j in sel.values()], 1, 'one top at most')
        add([(j, -1) for j in sel.values()], -1, 'one top at least')
        for t, i in enumerate(tail):
            add([(sel[i], 1), (mass[i], -1)], 0, f'top {i} must be occupied')
            add([(mass[i], 1), *((sel[j], -1) for j in tail[t:])], 0, f'occupied {i} must not exceed top')
        tags = {}
        for t in modes:
            lo, hi = (M0, M1) if t is None else (max(M0, cells[t][0]), max(M1, cells[t][1]))
            tags[t] = (max(0, S[0] - hi), S[1] - lo)
        double = sorted({z for l, h in tags.values() for z in range(max(1, 2 * l), 2 * h + 1)})
        dvar = {z: len(upper) + i for i, z in enumerate(double)}
        upper += [1] * len(double)
        add([(v, 1) for v in dvar.values()], 1, 'one delta atom at most')
        add([(v, -1) for v in dvar.values()], -1, 'one delta atom at least')
        for t, (l, h) in tags.items():
            add([(sel[t], 1), *((v, -1) for z, v in dvar.items() if 2 * l <= z <= 2 * h)], 0, f'delta in top range {t}')
        items = [(mass[i], cells[i], f'cell {i}') for i in active] + \
                [(None, v, f'anchor {k}') for k, v in anchors.items()]
        for j, (mvar, (a, b), key) in enumerate(items):
            neighbors = {z: [] for z in double}
            for k, (v, (c, d), _) in enumerate(items):
                if k == j:
                    continue
                for z in double:
                    if neighbors[z] is None:
                        continue
                    if any(2 * l <= z <= 2 * h for l, h in ((a - d, b - c), (c - b, d - a), (a + c, b + d))):
                        if v is None:
                            neighbors[z] = None
                        else:
                            neighbors[z].append(v)
            groups = {}
            for z, P in neighbors.items():
                if P is not None:
                    groups.setdefault(tuple(P), []).append(z)
            for P, atoms in groups.items():
                lhs = [*((dvar[z], 1) for z in atoms), *((v, -1) for v in P)]
                if mvar is not None:
                    lhs.append((mvar, 1))
                add(lhs, int(mvar is not None), f'delta support for {key} at {atoms}')
        archive = json.loads(gzip.decompress(pinned(HERE / ARCHIVE[0], ARCHIVE[1])))
        assert len(archive['cuts']) == CUTS
        for k, w in enumerate(archive['cuts']):
            rows.append([w['row'][0], w['row'][1], f'matching cut {k + 1}'])
        self.archive = archive
        self.base, self.rows = base, rows
        self.cells, self.mass, self.active, self.anchors = cells, mass, active, anchors
        self.S, self.modes, self.sel, self.tags = S, modes, sel, tags
        self.double, self.dvar, self.items = double, dvar, items
        self.F = {i for i, (v, _, _) in enumerate(items) if v is None}
        self.central = next(i for i, it in enumerate(items) if it[2] == 'anchor 1')
        # Second flip atoms.
        self.e_atoms = list(range(1, Z2_MAX + 1))
        self.evar = {z: len(upper) + i for i, z in enumerate(self.e_atoms)}
        upper += [1] * len(self.e_atoms)
        self.upper = upper
        self.new_rows = self.second_flip_rows()
        self.static = []
        if static and STATIC[1]:
            self.static = json.loads(gzip.decompress(pinned(HERE / STATIC[0], STATIC[1])))['anchor_cuts']
            self.new_rows += [[w['row'][0], w['row'][1], f'anchor cut {k}'] for k, w in enumerate(self.static)]
        self.third = third
        self.fvar = {}
        if third:
            atoms = list(range(Z3_RANGE[0], Z3_RANGE[1] + 1, 2))
            self.fvar = {z: len(self.upper) + i for i, z in enumerate(atoms)}
            self.upper = self.upper + [1] * len(atoms)
            self.new_rows += self.third_flip_rows()

    def third_flip_rows(self):
        """S-d3 is the third or fourth largest noncentral magnitude (README)."""
        out = []
        S0, S1 = self.S
        f = self.fvar
        out.append([sorted([j, 1] for j in f.values()), 1, 'one third atom at most'])
        out.append([sorted([j, -1] for j in f.values()), -1, 'one third atom at least'])
        noncentral = [i for i in range(len(self.items)) if i != self.central]
        for z in f:
            high = [i for i in noncentral if 2 * self.items[i][1][1] >= 2 * S0 - z]
            fixed = sum(1 for i in high if i in self.F)
            coeff = [[f[z], 3]] + [[self.items[i][0], -1] for i in high if i not in self.F]
            out.append([sorted(coeff), fixed, f'third order hull low {z}'])
            above = [i for i in noncentral if 2 * self.items[i][1][0] > 2 * S1 - z]
            fixed = sum(1 for i in above if i in self.F)
            free = [i for i in above if i not in self.F]
            K = len(free) + fixed - 3
            if K <= 0:
                continue
            coeff = [[f[z], K]] + [[self.items[i][0], 1] for i in free]
            out.append([sorted(coeff), 3 + K - fixed, f'third order hull high {z}'])
        return out

    def third_atoms(self, X):
        S0, S1 = self.S
        boxes = [self.items[i][1] for i in X if i != self.central]
        lows = sorted((b[0] for b in boxes), reverse=True)
        highs = sorted((b[1] for b in boxes), reverse=True)
        return [z for z in self.fvar if 2 * (S0 - highs[2]) <= z <= 2 * (S1 - lows[3])]

    def second_flip_rows(self):
        """Structural rows for e (README, 'Pair-square method', items 1-3)."""
        out = []
        S0, S1 = self.S
        e, d = self.evar, self.dvar
        out.append([sorted([j, 1] for j in e.values()), 1, 'one second atom at most'])
        out.append([sorted([j, -1] for j in e.values()), -1, 'one second atom at least'])
        out.append([sorted([[d[z], z] for z in d] + [[e[z], -z] for z in e]), -GAP, 'z1 + 4 <= z2'])
        for z in d:
            if z < Z1_MIN:
                out.append([[[d[z], 1]], 0, f'z1 >= 4 excludes {z}'])
        noncentral = [i for i in range(len(self.items)) if i != self.central]
        for z in self.e_atoms:
            # At least two occupied noncentral boxes have 2*hi >= 2*S0 - z.
            high = [i for i in noncentral if 2 * self.items[i][1][1] >= 2 * S0 - z]
            fixed = sum(1 for i in high if i in self.F)
            coeff = [[e[z], 2]] + [[self.items[i][0], -1] for i in high if i not in self.F]
            out.append([sorted(coeff), fixed, f'second order hull low {z}'])
            # At most one occupied noncentral box has 2*lo > 2*S1 - z.
            above = [i for i in noncentral if 2 * self.items[i][1][0] > 2 * S1 - z]
            fixed = sum(1 for i in above if i in self.F)
            free = [i for i in above if i not in self.F]
            K = len(free) + fixed - 1
            if K <= 0:
                continue
            coeff = [[e[z], K]] + [[self.items[i][0], 1] for i in free]
            out.append([sorted(coeff), 1 + K - fixed, f'second order hull high {z}'])
        return out

    # --- helpers on integer vectors -------------------------------------------------
    def check(self, x, rows):
        assert len(x) == len(self.upper) and all(type(a) is int and 0 <= a <= b for a, b in zip(x, self.upper))
        return [label for ab, b, label in rows if sum(x[i] * a for i, a in ab) > b]

    def occupied(self, x):
        return self.F | {i for i, (v, _, _) in enumerate(self.items) if v is not None and x[v]}

    def selected(self, x):
        t, = (t for t in self.modes if x[self.sel[t]])
        z1, = (z for z, j in self.dvar.items() if x[j])
        z2, = (z for z, j in self.evar.items() if x[j])
        return t, z1, z2

    def hull_pairs(self, X):
        """Half-grid pairs allowed for occupancy X (top two order statistics)."""
        S0, S1 = self.S
        boxes = [self.items[i][1] for i in X if i != self.central]
        lows = sorted((b[0] for b in boxes), reverse=True)
        highs = sorted((b[1] for b in boxes), reverse=True)
        (a, b), (c, d) = [(max(0, S0 - h), S1 - l) for h, l in zip(highs[:2], lows[:2])]
        return [(z1, z2) for z1 in range(max(Z1_MIN, 2 * a), 2 * b + 1) for z2 in range(max(1, 2 * c), 2 * d + 1)
                if z1 + GAP <= z2 <= Z2_MAX and z1 in self.dvar]


# --- matching barriers (copied from shared-delta-multicut/replay.py) ------------------
def make_graph(items):
    @lru_cache(None)
    def graph(z):
        E = [set() for _ in items]
        for (i, (_, (a, b), _)), (j, (_, (c, d), _)) in combinations(enumerate(items), 2):
            if any(2 * l <= z <= 2 * h for l, h in ((a - d, b - c), (c - b, d - a), (a + c, b + d))):
                E[i].add(j)
                E[j].add(i)
        return E
    return graph


def components(E, R):
    R = set(R)
    while R:
        w = min(R)
        R.remove(w)
        C = {w}
        Q = [w]
        while Q:
            for j in sorted(E[Q.pop()] & R):
                R.remove(j)
                C.add(j)
                Q.append(j)
        yield C


def barriers(E, X):
    odd = [C for C in components(E, X) if len(C) % 2]
    if odd:
        return set(), odd

    @lru_cache(None)
    def best(A):
        if not A:
            return 0
        i = min(A, key=lambda i: (len(E[i] & A), i))
        R = A - {i}
        m = best(R)
        for j in sorted(E[i] & R):
            m = max(m, 1 + best(R - {j}))
            if m * 2 == len(A):
                break
        return m
    X = frozenset(X)
    v = best(X)
    if 2 * v == len(X):
        return None
    D = {i for i in X if best(X - {i}) == v}
    T = set.union(set(), *(E[i] for i in D)) & X - D
    odd = [C for C in components(E, X - T) if len(C) % 2]
    assert len(odd) > len(T)
    return T, odd


def matching_cuts(M, graph, X, z, selector):
    """Tutte-barrier rows at shift z conditioned on binary column selector."""
    E = graph(z)
    b = barriers(E, X)
    if b is None:
        return None
    T, odd = b
    batches = [odd] if T else [odd, *([[c] for c in odd] if len(odd) > 1 else [])]
    out = []
    for co in batches:
        U = set.union(*co)
        V = set.union(*(E[i] for i in U)) - U
        row = sorted([[M.items[i][0], 1] for i in U - M.F] + [[M.items[i][0], -1] for i in V - M.F] +
                     [[selector, len(co)]])
        rhs = len(U - M.F) + len(V & M.F)
        assert len(co) - len(V & X) > 0
        out.append({'atom': z, 'odd': [sorted(c) for c in co], 'row': [row, rhs]})
    return out


# --- signed squares ------------------------------------------------------------------
class Squares:
    """All signed squares over the full slot universe at a doubled pair."""

    def __init__(self, M):
        self.M = M
        self.box = [(2 * lo, 2 * hi) for _, (lo, hi), _ in M.items]
        signed = sorted((a, b, i) for i, (u, v) in enumerate(self.box) for a, b in ((u, v), (-v, -u))
                        if i != M.central)
        positive = sorted((u, v, i) for i, (u, v) in enumerate(self.box) if i != M.central)
        self.lists = {}
        for name, lst in (('signed', signed), ('positive', positive)):
            self.lists[name] = (lst, [a for a, _, _ in lst], max(b - a for a, b, _ in lst))

    def near(self, name, lo, hi):
        lst, keys, width = self.lists[name]
        return [(i, a, b) for a, b, i in lst[bisect_left(keys, lo - width):bisect_right(keys, hi)]
                if a <= hi and lo <= b]

    @lru_cache(maxsize=4096)
    def at(self, d1, d2):
        edges = set()
        for i, (A, B) in enumerate(self.box):
            name = 'positive' if i == self.M.central else 'signed'
            nb = [[(j, a + s, b + s) for j, a, b in self.near(name, A - s, B - s)] for s in (d1, d2, d1 + d2)]
            for (j, l1, h1), (k, l2, h2), (l, l3, h3) in product(*nb):
                if len({i, j, k, l}) == 4 and max(A, l1, l2, l3) <= min(B, h1, h2, h3):
                    edges.add(frozenset((i, j, k, l)))
        through = {}
        for e in edges:
            for v in e:
                through.setdefault(v, []).append(e)
        return through


def hitting_set(squares, X, v):
    """Greedy small set of unoccupied slots meeting every square through v."""
    todo = [e - {v} for e in squares]
    if any(e <= X for e in todo):
        return None
    todo = [e - X for e in todo]
    H = set()
    while todo:
        c = Counter(u for e in todo for u in e)
        u = min(c, key=lambda u: (-c[u], u))
        H.add(u)
        todo = [e for e in todo if u not in e]
    return H


def square_cuts(M, sq, X, pairs):
    """Square-support witnesses for every pair where some slot lacks local support.

    Returns (witnesses, unresolved_pairs); unresolved pairs have local support for
    every occupied slot and need an exact-cover check."""
    by_key = {}
    unresolved = []
    for z1, z2 in pairs:
        through = sq.at(z1, z2)
        best = None
        for v in sorted(X):
            H = hitting_set(through.get(v, []), X, v)
            if H is not None and (best is None or (len(H), v) < (len(best[1]), best[0])):
                best = (v, H)
                if not H:
                    break
        if best is None:
            unresolved.append((z1, z2))
            continue
        v, H = best
        by_key.setdefault((z1, v, tuple(sorted(H))), []).append(z2)
    out = []
    for (z1, v, H), z2s in sorted(by_key.items()):
        out.append(square_row(M, z1, z2s, v, H))
    return out, unresolved


def square_row(M, z1, z2s, v, H):
    coeff = Counter({M.dvar[z1]: 1})
    for z in z2s:
        coeff[M.evar[z]] += 1
    for u in H:
        coeff[M.items[u][0]] -= 1
    rhs = 1
    if v not in M.F:
        coeff[M.items[v][0]] += 1
        rhs = 2
    return {'z1': z1, 'z2': sorted(z2s), 'v': v, 'H': list(H),
            'row': [sorted([j, a] for j, a in coeff.items() if a), rhs]}


def exact_cover_pair(M, sq, X, z1, z2):
    through = sq.at(z1, z2)
    order = sorted(X)
    index = {v: k for k, v in enumerate(order)}
    edges = {e for v in X for e in through.get(v, []) if e <= X}
    top = [sum(1 << index[u] for u in e) for e in edges if M.central in e]
    rest = [sum(1 << index[u] for u in e) for e in edges if M.central not in e]
    spec = importlib.util.spec_from_file_location('ssreplay', HERE / 'replay.py')
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.exact_cover(len(order), top, rest)


def build_static(M, sq, max_h=2):
    """Occupancy-independent square-support cuts for the nine fixed anchors."""
    A = set(M.F)
    groups = {}
    for z1 in M.double:
        if z1 < Z1_MIN:
            continue
        for z2 in range(z1 + GAP, Z2_MAX + 1):
            through = sq.at(z1, z2)
            for v in sorted(A):
                H = hitting_set(through.get(v, []), A, v)
                if H is not None and len(H) <= max_h:
                    groups.setdefault((z1, v, tuple(sorted(H))), []).append(z2)
        sq.at.cache_clear()
    return [square_row(M, z1, z2s, v, H) for (z1, v, H), z2s in sorted(groups.items())]


# --- driver ----------------------------------------------------------------------------
def all_rows(M, state):
    rows = M.base + M.rows + M.new_rows
    for kind in KINDS:
        rows += [[w['row'][0], w['row'][1], f'{kind} {k}'] for k, w in enumerate(state[kind])]
    return rows


def process(M, graph, sq, state, x, log, seed=False):
    X = M.occupied(x)
    assert len(X) == 32
    pairs = M.hull_pairs(X)
    if seed:
        t = next(t for t in M.modes if x[M.sel[t]])
        z1 = z2 = None
    else:
        t, z1, z2 = M.selected(x)
        assert (z1, z2) in pairs
    seen = {json.dumps(w['row']) for k in KINDS for w in state[k]}
    seen |= {json.dumps(r[:2]) for r in M.rows}
    added = Counter()

    def push(kind, w):
        key = json.dumps(w['row'])
        if key not in seen:
            seen.add(key)
            state[kind].append(w)
            added[kind] += 1
    z1s = sorted({p[0] for p in pairs})
    z2s = sorted({p[1] for p in pairs})
    for z in z1s:
        for w in matching_cuts(M, graph, X, z, M.dvar[z]) or []:
            if len(set().union(*map(set, w['odd']))) > 1:
                push('d1_cuts', w)
    for z in z2s:
        for w in matching_cuts(M, graph, X, z, M.evar[z]) or []:
            push('d2_cuts', w)
    merged = {}
    for z in (M.third_atoms(X) if M.third else []):
        for w in matching_cuts(M, graph, X, z, M.fvar[z]) or []:
            q = len(w['odd'])
            rest = [t for t in w['row'][0] if t[0] != M.fvar[z]]
            key = json.dumps([w['odd'], rest, w['row'][1], q])
            merged.setdefault(key, []).append(z)
    for key, zs in merged.items():
        odd, rest, rhs, q = json.loads(key)
        row = sorted(rest + [[M.fvar[z], q] for z in zs])
        push('d3_cuts', {'atoms': zs, 'odd': odd, 'row': [row, rhs]})
    sqw, unresolved = square_cuts(M, sq, X, pairs)
    for w in sqw:
        push('square_cuts', w)
    covers = []
    for p in unresolved:
        if exact_cover_pair(M, sq, X, *p) is not None:
            covers.append(p)
        else:
            occ = sorted(M.items[i][0] for i in X - M.F)
            free = sorted(M.items[i][0] for i in range(len(M.items)) if i not in X)
            row = sorted([[j, 1] for j in occ] + [[j, -1] for j in free] + [[M.dvar[p[0]], 1], [M.evar[p[1]], 1]])
            push('nogoods', {'z1': p[0], 'z2': p[1], 'occupied': sorted(X), 'row': [row, len(occ) + 1]})
    top = None if t is None else list(M.cells[t])
    rec = {'top': top, 'z1': z1, 'z2': z2, 'hull_pairs': len(pairs), 'unresolved': len(unresolved),
           'cover_pairs': covers, 'added': dict(sorted(added.items()))}
    log(json.dumps(rec))
    return rec


def solve_cpsat(M, rows, seconds, workers):
    from ortools.sat.python import cp_model
    model = cp_model.CpModel()
    x = [model.NewIntVar(0, u, f'x{i}') for i, u in enumerate(M.upper)]
    for co, b, _ in rows:
        model.Add(sum(a * x[j] for j, a in co) <= b)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = workers
    solver.parameters.random_seed = 2026
    status = solver.Solve(model)
    name = 'cpsat:' + solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        w = [int(solver.Value(v)) for v in x]
        if not M.check(w, rows):
            return name, w
    return name, None


def solve(M, rows, seconds):
    import numpy as np
    from scipy.optimize import milp, Bounds, LinearConstraint
    from scipy.sparse import coo_matrix
    import warnings
    ii, jj, vv, bb = [], [], [], []
    for i, (co, b, _) in enumerate(rows):
        bb.append(b)
        for j, a in co:
            ii.append(i)
            jj.append(j)
            vv.append(a)
    n = len(M.upper)
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        sol = milp(np.zeros(n), integrality=np.ones(n), bounds=Bounds(np.zeros(n), M.upper),
                   constraints=LinearConstraint(coo_matrix((vv, (ii, jj)), shape=(len(rows), n)).tocsc(), -np.inf, bb),
                   options={'threads': 1, 'parallel': False, 'time_limit': seconds})
    x = None
    if sol.x is not None and np.all(np.isfinite(sol.x)):
        w = list(map(int, np.rint(sol.x)))
        if not M.check(w, rows):
            x = w
    return int(sol.status), x


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('prior', type=Path)
    p.add_argument('out', type=Path, help='output archive (.json.gz)')
    p.add_argument('--resume', type=Path, help='earlier pair-square archive to verify and extend')
    p.add_argument('--audit', action='store_true', help='replay --resume exactly and stop')
    p.add_argument('--seconds', type=float, default=60)
    p.add_argument('--rounds', type=int, default=1)
    p.add_argument('--resume-sha', help='expected SHA-256 of --resume')
    p.add_argument('--solver', choices=('highs', 'cpsat'), default='highs')
    p.add_argument('--workers', type=int, default=2, help='CP-SAT workers')
    p.add_argument('--inject', type=Path, action='append', default=[],
                   help='externally found vector {"integers": [...]}, exactly checked and processed as a round')
    p.add_argument('--third', action='store_true', help='add the third-flip atom and its matching cuts')
    p.add_argument('--build-static', action='store_true', help='write the static anchor-cut archive to OUT')
    p.add_argument('--seed-archive', type=Path, action='append', default=[],
                   help='earlier pair-square archive whose solver vectors become extra seeds')
    args = p.parse_args()
    if args.build_static:
        M = Model(args.prior, static=False)
        cuts = build_static(M, Squares(M))
        blob = gzip.compress(json.dumps({'anchor_cuts': cuts}, separators=(',', ':')).encode(), mtime=0)
        args.out.write_bytes(blob)
        print(f"{len(cuts)} static anchor cuts; wrote {args.out.name} sha256 {sha256(blob).hexdigest()}")
        return
    third = args.third
    if args.resume:
        third = json.loads(gzip.decompress(args.resume.read_bytes())).get('options', {}).get('third', False)
    M = Model(args.prior, third=third)
    graph = make_graph(M.items)
    sq = Squares(M)
    state = {'trials': [], **{k: [] for k in KINDS}}
    if third:
        state['options'] = {'third': True}

    def log(s):
        print(s, flush=True)
    if args.resume:
        blob = args.resume.read_bytes()
        if args.resume_sha and sha256(blob).hexdigest() != args.resume_sha:
            raise ValueError('unexpected SHA-256 for --resume')
        saved = json.loads(gzip.decompress(blob))
        for trial in saved['trials']:
            x = trial['integer_candidate']
            if x is None:
                state['trials'].append(trial)
                continue
            if 'seed' in trial:
                rec = process(M, graph, sq, state, x, log, seed=True)
                assert rec == trial['result'], (rec, trial['result'])
                state['trials'].append(trial)
                continue
            assert not M.check(x, all_rows(M, state)), 'stored vector violates earlier rows'
            rec = process(M, graph, sq, state, x, log)
            assert rec == trial['result'], (rec, trial['result'])
            state['trials'].append(trial)
        for k in KINDS:
            assert state[k] == saved.get(k, []), k
        log(f"Exact replay verified {sum(len(state[k]) for k in KINDS)} "
            f"new rows beyond the 451 cuts, {len(state['trials'])} trials.")
        if args.audit:
            return
    else:
        # Seeds: every archived solver vector (all already excluded by the 451 rows),
        # padded with e = 0.  Their square cuts are valid for any vector.
        for k, trial in enumerate(M.archive['trials']):
            if trial.get('integer_candidate') is None:
                continue
            x = trial['integer_candidate'] + [0] * len(M.evar)
            rec = process(M, graph, sq, state, x, log, seed=True)
            state['trials'].append({'seed': k, 'integer_candidate': x, 'result': rec})
        for extra in args.seed_archive:
            for trial in json.loads(gzip.decompress(extra.read_bytes()))['trials']:
                if 'round' in trial and trial.get('integer_candidate') is not None:
                    x = trial['integer_candidate']
                    rec = process(M, graph, sq, state, x, log, seed=True)
                    state['trials'].append({'seed': f'{extra.name}:{trial["round"]}', 'integer_candidate': x,
                                            'result': rec})
    for path in args.inject:
        x = json.loads(path.read_text())['integers']
        rows = all_rows(M, state)
        assert len(x) == len(M.upper) and not M.check(x, rows), 'injected vector violates a row'
        trial = {'round': sum('round' in t for t in state['trials']) + 1, 'status': 'external',
                 'rows': len(rows), 'integer_candidate': x}
        trial['result'] = process(M, graph, sq, state, x, log)
        log(json.dumps({k: v for k, v in trial.items() if k not in ('integer_candidate', 'result')}))
        state['trials'].append(trial)
    import numpy, scipy
    engine = 'HiGHS threads 1'
    if args.solver == 'cpsat':
        import ortools
        engine = f'OR-Tools {ortools.__version__} CP-SAT workers {args.workers} seed 2026'
    log(f"SciPy {scipy.__version__}, NumPy {numpy.__version__}, {engine}, {args.rounds} rounds of up to {args.seconds:g}s")
    for _ in range(args.rounds):
        rows = all_rows(M, state)
        if args.solver == 'cpsat':
            status, x = solve_cpsat(M, rows, args.seconds, args.workers)
        else:
            status, x = solve(M, rows, args.seconds)
        trial = {'round': sum('round' in t for t in state['trials']) + 1, 'status': status, 'rows': len(rows), 'integer_candidate': x}
        if x is not None:
            trial['result'] = process(M, graph, sq, state, x, log)
        log(json.dumps({k: v for k, v in trial.items() if k not in ('integer_candidate', 'result')}))
        state['trials'].append(trial)
        blob = gzip.compress(json.dumps(state, separators=(',', ':')).encode(), mtime=0)
        args.out.write_bytes(blob)
        log(f"wrote {args.out.name} sha256 {sha256(blob).hexdigest()}")
        if x is None or trial['result']['cover_pairs']:
            break


if __name__ == '__main__':
    main()
