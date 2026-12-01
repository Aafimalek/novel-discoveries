#!/usr/bin/env python3
"""Exact unit-separation branch-and-bound for one 9-variable branch duty.

Hypotheses (each necessary for any configuration in the duty):
  * every row a.x <= b of the duty model in duty-models.json (pinned hash);
  * unit separation: |c.x| >= 1 for every nonzero c in {-1,0,1}^9.
A separation node on c has children c.x >= 1 ('pos') and c.x <= -1 ('neg').
Every leaf carries exact rational Farkas multipliers.  The float LP (HiGHS)
only steers the search; a point satisfying all 9,841 separation vectors is
reported (and written) instead of a certificate.
Usage: sep_bb.py duty-models.json DUTY_ID OUT.json.gz [--limit N]
"""
import argparse, ctypes, gzip, json, itertools, sys, time
from hashlib import sha256
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'anchor-separation'))
import exactlp  # noqa: E402

MODELS_SHA = 'c41a06b604aa0840b0f9652061e2980a662d987304c572a2a8b8178bb75fa47c'
SEPS = [v for v in itertools.product((-1, 0, 1), repeat=9) if any(v) and next(x for x in v if x) > 0]


def low_priority():
    try:
        ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
    except Exception:
        import os
        try:
            os.nice(10)
        except Exception:
            pass


def load(path, did):
    blob = Path(path).read_bytes()
    assert sha256(blob).hexdigest() == MODELS_SHA, 'duty-models.json hash mismatch'
    doc = json.loads(blob)
    d = next(d for d in doc['duties'] if d['id'] == did)
    return d, [([int(a) for a in r], int(b)) for r, b in d['rows']]


class Search:
    def __init__(self, rows, limit):
        self.src = rows
        self.limit = limit
        self.nodes = self.leaves = self.maxd = 0
        self.C = np.array(SEPS, float)
        self.point = None

    def lp(self, extra):
        rows = self.src + extra
        A = np.array([[float(a) for a in co] + [-1.0] for co, _ in rows])
        b = np.array([float(r) for _, r in rows])
        cost = np.zeros(10)
        cost[-1] = 1
        r = linprog(cost, A_ub=A, b_ub=b, bounds=[(None, None)] * 9 + [(-1, None)], method='highs')
        assert r.status == 0, r.message
        if r.fun > 1e-7:
            duals = -r.ineqlin.marginals
            hint = [i for i, v in enumerate(duals) if v > 1e-10]
            y = exactlp.farkas(rows, 9, hint)
            if y is None:
                raise RuntimeError('no exact Farkas certificate at an infeasible node')
            return None, y
        return r.x[:9], None

    def node(self, srows, skeys, depth):
        self.nodes += 1
        self.maxd = max(self.maxd, depth)
        if self.nodes > self.limit:
            raise TimeoutError
        x, y = self.lp(srows)
        if y is not None:
            self.leaves += 1
            keys = [['src', i] for i in range(len(self.src))] + skeys
            return {'farkas': [[keys[i], str(v)] for i, v in sorted(y.items())]}
        v = np.abs(self.C @ x)
        used = {tuple(k[1]) for k in skeys}
        ci = next((int(i) for i in np.argsort(v, kind='stable') if v[i] < 1 - 1e-9 and SEPS[int(i)] not in used), None)
        if ci is None:
            self.point = [repr(float(t)) for t in x]
            raise LookupError
        c = SEPS[ci]
        out = {'sep': list(c)}
        for name, sg in (('pos', 1), ('neg', -1)):
            row = ([-sg * a for a in c], -1)
            out[name] = self.node(srows + [row], skeys + [['sep', list(c), sg]], depth + 1)
        return out


def main():
    p = argparse.ArgumentParser()
    p.add_argument('models', type=Path)
    p.add_argument('duty')
    p.add_argument('out', type=Path)
    p.add_argument('--limit', type=int, default=2 * 10 ** 6)
    a = p.parse_args()
    low_priority()
    sys.setrecursionlimit(100000)
    d, rows = load(a.models, a.duty)
    S = Search(rows, a.limit)
    t0 = time.time()
    status = 'closed'
    try:
        tree = S.node([], [], 0)
    except TimeoutError:
        status, tree = 'limit', None
    except LookupError:
        status, tree = 'point', None
    rec = {'duty': a.duty, 'word': d['word'], 'status': status, 'nodes': S.nodes, 'leaves': S.leaves,
           'max_depth': S.maxd, 'seconds': round(time.time() - t0, 1)}
    if status == 'closed':
        blob = gzip.compress(json.dumps({'models_sha256': MODELS_SHA, 'duty': a.duty, 'tree': tree},
                                        separators=(',', ':')).encode(), mtime=0)
        a.out.write_bytes(blob)
        rec['sha256'] = sha256(blob).hexdigest()
        rec['bytes'] = len(blob)
    elif status == 'point':
        rec['point'] = S.point
    print(json.dumps(rec), flush=True)


if __name__ == '__main__':
    main()
