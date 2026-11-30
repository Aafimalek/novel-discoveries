#!/usr/bin/env python3
"""Faster producer for the same certificate format as sep_bb.py.

Identical hypotheses and tree format (checked by check_sep_bb.py).  The LP is
kept in one warm-started HiGHS instance (highspy): DFS adds a separation row on
the way down and deletes it on the way up.  Optional strong branching: among
the K smallest violated |c.x|, pick the c whose weaker child has the largest
elastic infeasibility.  Exact Farkas multipliers on the LP dual support are
computed in Fractions (../anchor-separation/exactlp.py) as before. With
--project-close the LP and support solve use seven coordinates, and the
certificate is lifted back to the original rows.
Usage: sep_bb_fast.py duty-models.json DUTY OUT.json.gz [--limit N] [--strong K]
"""
import argparse, ctypes, gzip, json, itertools, sys, time
from hashlib import sha256
from pathlib import Path
import numpy as np
from fractions import Fraction as F
import highspy
from close_fold import forms as close_forms, inequality as fold_inequality, supported as supports_fold
from close_projection import CloseProjection, expand, project_row
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'anchor-separation'))
import exactlp  # noqa: E402

MODELS_SHA = 'c41a06b604aa0840b0f9652061e2980a662d987304c572a2a8b8178bb75fa47c'
SEPS = [v for v in itertools.product((-1, 0, 1), repeat=9) if any(v) and next(x for x in v if x) > 0]
INF = highspy.kHighsInf


def low_priority():
    try:
        ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
    except Exception:
        pass


def solve_support(rows, J):
    """Exact y >= 0 on support J with sum y_i a_i = 0, sum y_i b_i = -1, if the
    integer system determines it uniquely (fraction-free Bareiss elimination)."""
    n = len(rows[0][0])
    if not J or len(J) > n + 1:
        return None
    m = len(J)
    M = [[int(rows[j][0][r]) for j in J] + [0] for r in range(n)] + [[int(rows[j][1]) for j in J] + [-1]]
    prev = 1
    r = 0
    for c in range(m):
        k = next((i for i in range(r, n + 1) if M[i][c] != 0), None)
        if k is None:
            return None
        M[r], M[k] = M[k], M[r]
        for i in range(r + 1, n + 1):
            M[i] = [(M[r][c] * M[i][t] - M[i][c] * M[r][t]) // prev for t in range(m + 1)]
        prev = M[r][c]
        r += 1
    if any(M[i][m] != 0 for i in range(r, n + 1)):
        return None
    # back substitution on the upper-triangular m x m block
    y = [F(0)] * m
    for i in range(m - 1, -1, -1):
        acc = F(M[i][m]) - sum(F(M[i][t]) * y[t] for t in range(i + 1, m))
        y[i] = acc / M[i][i]
    if any(v < 0 for v in y):
        return None
    out = {J[c]: y[c] for c in range(m) if y[c]}
    return out if exactlp.check(rows, n, out) else None


def slice_rows(lo, hi):
    out = [([0] * 6 + [1, -1, 0], -lo)]
    if hi is not None:
        out.append(([0] * 6 + [-1, 1, 0], hi))
    return out


class LP:
    def __init__(self, rows, projected):
        self.projected = projected
        self.dimension = 7 if projected else 9
        self.rows = []
        h = highspy.Highs()
        h.setOptionValue('output_flag', False)
        h.setOptionValue('threads', 1)
        for _ in range(self.dimension):
            h.addVar(-INF, INF)
        h.addVar(-1.0, INF)
        h.changeColCost(self.dimension, 1.0)
        self.h = h
        for a, b in rows:
            self.push(a, b)

    def push(self, a, b):
        if self.projected:
            a, b = project_row((a, b))
        idx = np.array([j for j in range(self.dimension) if a[j]] + [self.dimension], dtype=np.int32)
        val = np.array([float(a[j]) for j in range(self.dimension) if a[j]] + [-1.0])
        self.h.addRow(-INF, float(b), len(idx), idx, val)
        self.rows.append((a, b))

    def pop(self):
        self.rows.pop()
        self.h.deleteRows(1, np.array([len(self.rows)], dtype=np.int32))

    def solve(self):
        self.h.run()
        st = self.h.getModelStatus()
        assert st == highspy.HighsModelStatus.kOptimal, st
        sol = self.h.getSolution()
        point = sol.col_value[:self.dimension]
        if self.projected:
            point = expand(point)
        return self.h.getInfo().objective_function_value, np.array(point), np.array(sol.row_dual)


class Search:
    def __init__(self, rows, limit, strong, close_fold, project_close=False):
        self.src = rows
        self.projection = CloseProjection(rows) if project_close else None
        self.lp = LP(rows, project_close)
        self.limit = limit
        self.strong = strong
        self.nodes = self.leaves = self.maxd = self.lps = 0
        self.rule = 'fold' if close_fold else 'sep'
        self.forms = list(close_forms()) if close_fold else SEPS
        self.negative = [fold_inequality(c, -1) if close_fold else (c, -1) for c in self.forms]
        self.C = np.array([a for a, _ in self.negative], float)
        self.threshold = np.array([-rhs for _, rhs in self.negative], float)
        self.point = None
        self.hint_sizes = []
        self.fallbacks = 0

    def farkas(self, srows, duals):
        hint = [i for i, v in enumerate(duals) if abs(v) > 1e-9]
        self.hint_sizes.append(len(hint))
        y = solve_support(self.lp.rows, hint)
        if y is None:
            self.fallbacks += 1
            y = exactlp.farkas(self.lp.rows, self.lp.dimension, hint)
            if y is None:
                raise RuntimeError('no exact Farkas certificate at an infeasible node')
        if self.projection is None:
            return y
        rows = self.src + srows
        y = self.projection.lift(rows, y)
        if not exactlp.check(rows, 9, y):
            raise RuntimeError('failed to lift exact Farkas certificate')
        return y

    def row(self, index, sign):
        a, rhs = self.negative[index]
        return [-sign * coeff for coeff in a], rhs

    def child_value(self, index, sign):
        self.lp.push(*self.row(index, sign))
        self.lps += 1
        t, _, _ = self.lp.solve()
        self.lp.pop()
        return t

    def node(self, srows, skeys, depth):
        self.nodes += 1
        self.maxd = max(self.maxd, depth)
        if self.nodes > self.limit:
            raise TimeoutError
        self.lps += 1
        t, x, duals = self.lp.solve()
        if t > 1e-7:
            y = self.farkas(srows, duals)
            self.leaves += 1
            keys = [['src', i] for i in range(len(self.src))] + skeys
            return {'farkas': [[keys[i], str(v)] for i, v in sorted(y.items())]}
        v = np.abs(self.C @ x) / self.threshold
        used = {tuple(k[1]) for k in skeys}
        low = np.nonzero(v < 1 - 1e-9)[0]
        low = low[np.argsort(v[low], kind='stable')]
        cand = [int(i) for i in low if self.forms[int(i)] not in used]
        if not cand:
            self.point = [repr(float(q)) for q in x]
            raise LookupError
        ci = cand[0]
        if self.strong > 1 and len(cand) > 1:
            best = None
            for i in cand[:self.strong]:
                sc = min(self.child_value(i, 1), self.child_value(i, -1))
                if best is None or sc > best[0] + 1e-12:
                    best = (sc, i)
            ci = best[1]
        c = self.forms[ci]
        out = {self.rule: list(c)}
        for name, sg in (('pos', 1), ('neg', -1)):
            row = self.row(ci, sg)
            self.lp.push(*row)
            out[name] = self.node(srows + [row], skeys + [[self.rule, list(c), sg]], depth + 1)
            self.lp.pop()
        return out


def main():
    p = argparse.ArgumentParser()
    p.add_argument('models', type=Path)
    p.add_argument('duty')
    p.add_argument('out', type=Path)
    p.add_argument('--limit', type=int, default=2 * 10 ** 6)
    p.add_argument('--strong', type=int, default=1)
    p.add_argument('--close-fold', action='store_true', help='branch on exact grouped close-triple forms')
    p.add_argument('--project-close', action='store_true',
                   help='substitute the two close equalities in the LP and lift certificates')
    p.add_argument('--slice', nargs=2, help='restrict to LO <= x8-x7 <= HI (integers; HI may be inf)')
    a = p.parse_args()
    if a.limit <= 0 or a.strong <= 0:
        p.error('--limit and --strong must be positive')
    if a.out.exists():
        p.error('output path already exists')
    low_priority()
    sys.setrecursionlimit(100000)
    blob = a.models.read_bytes()
    assert sha256(blob).hexdigest() == MODELS_SHA, 'duty-models.json hash mismatch'
    d = next(d for d in json.loads(blob)['duties'] if d['id'] == a.duty)
    if (a.close_fold or a.project_close) and not supports_fold(d):
        p.error('--close-fold and --project-close require a close duty with both terminal equalities')
    rows = [([int(t) for t in r], int(b)) for r, b in d['rows']]
    sl = None
    if a.slice:
        try:
            lo, hi = int(a.slice[0]), (None if a.slice[1] == 'inf' else int(a.slice[1]))
        except ValueError:
            p.error('slice endpoints must be integers, or use inf for the upper endpoint')
        if hi is not None and hi < lo:
            p.error('slice endpoints are reversed')
        sl = [lo, hi]
        rows = rows + slice_rows(lo, hi)
    S = Search(rows, a.limit, a.strong, a.close_fold, a.project_close)
    t0 = time.time()
    status = 'closed'
    try:
        tree = S.node([], [], 0)
    except TimeoutError:
        status, tree = 'limit', None
    except LookupError:
        status, tree = 'point', None
    rec = {'duty': a.duty, 'slice': sl, 'word': d['word'], 'status': status, 'nodes': S.nodes, 'leaves': S.leaves,
           'lps': S.lps, 'max_depth': S.maxd, 'strong': a.strong, 'rule': S.rule, 'candidate_forms': len(S.forms),
           'lp_dimension': S.lp.dimension, 'fallbacks': S.fallbacks, 'max_support': max(S.hint_sizes, default=0), 'seconds': round(time.time() - t0, 1)}
    if status == 'closed':
        hdr = {'models_sha256': MODELS_SHA, 'duty': a.duty, 'tree': tree}
        if sl:
            hdr['slice'] = sl
        out = gzip.compress(json.dumps(hdr,
                                       separators=(',', ':')).encode(), mtime=0)
        a.out.write_bytes(out)
        rec['sha256'] = sha256(out).hexdigest()
        rec['bytes'] = len(out)
    elif status == 'point':
        rec['point'] = S.point
    print(json.dumps(rec), flush=True)


if __name__ == '__main__':
    main()
