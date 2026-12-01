#!/usr/bin/env python3
"""Exact anchor-pattern and separation branch-and-bound for the ID0/m=9 source.

Variables: the 18 source columns (x1..x9 and nine prefix values).
Hypotheses used (all necessary for any configuration in the duty):
  * every pinned source row  a.x <= b  (strict rows relaxed to <=);
  * each prefix_k equals eps_k . (x1..x6) for some eps_k in {-1,1}^6
    (the nine anchors are first-six full-signed sums);
  * unit separation: |c.(x1..x9)| >= 1 for every nonzero c in {-1,0,1}^9.
The search branches on eps_k for the eight non-central anchors (64 children
each) and then on violated separation vectors c (two children: c.x >= 1 and
c.x <= -1).  Every leaf carries exact rational Farkas multipliers.
"""
import argparse, gzip, json, itertools, sys, time
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, str(Path(__file__).resolve().parent))
import exactlp

SOURCE_SHA = "0579f3860262c7b1a883f54f6760ff09798cb324427aa3d09623e83e8fa23881"
ANCHORS = ['prefix_61', 'prefix_64', 'prefix_40', 'prefix_43', 'prefix_41', 'prefix_44', 'prefix_59', 'prefix_62']
PATS = [''.join(p) for p in itertools.product('-+', repeat=6)]
SEPS = [v for v in itertools.product((-1, 0, 1), repeat=9) if any(v) and next(x for x in v if x) > 0]


def load(path):
    blob = Path(path).read_bytes()
    assert sha256(blob).hexdigest() == SOURCE_SHA
    s = json.loads(blob)
    cols = s['columns']
    assert cols[:9] == [f'x{i}' for i in range(1, 10)] and len(cols) == 18
    rows = [([F(a) for a in r], F(b)) for r, b, _ in s['rows']]
    return s, cols, rows


def anchor_rows(cols, k, pat):
    """prefix_k - eps.x <= 0 and >= 0."""
    j = cols.index(k)
    co = [F(0)] * 18
    co[j] = F(1)
    for i, ch in enumerate(pat):
        co[i] = F(-1 if ch == '+' else 1)
    return [(co, F(0)), ([-a for a in co], F(0))]


def sep_row(c, sgn):
    """sgn*c.x >= 1  as  -sgn*c.x <= -1."""
    co = [F(-sgn * a) for a in c] + [F(0)] * 9
    return (co, F(-1))


class Search:
    def __init__(self, rows, cols, limit):
        self.src = rows
        self.cols = cols
        self.limit = limit
        self.nodes = 0
        self.leaves = 0
        self.lps = 0
        self.C = np.array(SEPS, float)
        self.shard = None

    def lp(self, extra):
        rows = self.src + extra
        A = np.array([[float(a) for a in co] + [-1.0] for co, _ in rows])
        b = np.array([float(r) for _, r in rows])
        # elastic: min t, A x - t <= b, t >= -1 (bounded margin)
        cost = np.zeros(19)
        cost[-1] = 1
        self.lps += 1
        r = linprog(cost, A_ub=A, b_ub=b, bounds=[(None, None)] * 18 + [(-1, None)], method='highs')
        assert r.status == 0, r.message
        if r.fun > 1e-7:
            duals = -r.ineqlin.marginals
            hint = [i for i, v in enumerate(duals) if v > 1e-10]
            y = exactlp.farkas(rows, 18, hint)
            if y is None:
                raise RuntimeError('no exact Farkas certificate at an infeasible node')
            return None, y
        return r.x[:18], None

    def leaf(self, y, keys):
        self.leaves += 1
        return {'farkas': [[keys[i], str(v)] for i, v in sorted(y.items())]}

    def keys_for(self, akeys, skeys):
        return [['src', i] for i in range(len(self.src))] + akeys + skeys

    def anchors(self, d, extra, akeys):
        self.nodes += 1
        if self.nodes > self.limit:
            raise TimeoutError
        x, y = self.lp(extra)
        if y is not None:
            return self.leaf(y, self.keys_for(akeys, []))
        if d == len(ANCHORS):
            return self.separate(extra, akeys, [], [])
        k = ANCHORS[d]
        kids = {}
        for pi, pat in enumerate(PATS):
            if d == 0 and self.shard is not None and pi % self.shard[1] != self.shard[0]:
                continue
            ar = anchor_rows(self.cols, k, pat)
            kids[pat] = self.anchors(d + 1, extra + ar, akeys + [['anc', k, pat, '<='], ['anc', k, pat, '>=']])
        return {'anchor': k, 'children': kids}

    def separate(self, extra, akeys, srows, skeys):
        self.nodes += 1
        if self.nodes > self.limit:
            raise TimeoutError
        x, y = self.lp(extra + srows)
        if y is not None:
            return self.leaf(y, self.keys_for(akeys, skeys))
        v = np.abs(self.C @ x[:9])
        used = {tuple(k[1]) for k in skeys}
        ci = next((int(i) for i in np.argsort(v, kind='stable') if v[i] < 1 - 1e-9 and SEPS[int(i)] not in used), None)
        if ci is None:
            return {'point': [repr(t) for t in x]}
        c = SEPS[ci]
        out = {'sep': list(c)}
        for name, sg in (('pos', 1), ('neg', -1)):
            out[name] = self.separate(extra, akeys, srows + [sep_row(c, sg)], skeys + [['sep', list(c), sg]])
        return out


def main():
    p = argparse.ArgumentParser()
    p.add_argument('source', type=Path)
    p.add_argument('out', type=Path)
    p.add_argument('--limit', type=int, default=10 ** 7)
    p.add_argument('--shard', help='i/k: only first-anchor patterns with index = i mod k')
    a = p.parse_args()
    s, cols, rows = load(a.source)
    S = Search(rows, cols, a.limit)
    if a.shard:
        S.shard = tuple(map(int, a.shard.split('/')))
    t0 = time.time()
    tree = S.anchors(0, [], [])
    blob = gzip.compress(json.dumps({'source_sha256': SOURCE_SHA, 'anchors': ANCHORS, 'shard': a.shard, 'tree': tree},
                                    separators=(',', ':')).encode(), mtime=0)
    a.out.write_bytes(blob)
    print(json.dumps({'nodes': S.nodes, 'leaves': S.leaves, 'lps': S.lps, 'seconds': round(time.time() - t0, 1),
                      'sha256': sha256(blob).hexdigest()}))


if __name__ == '__main__':
    main()
