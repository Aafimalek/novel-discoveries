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
--wide-fold groups the top-pair inequalities in eight coordinates.
Use --checkpoint to retain exact leaves on a bounded run and --resume to
verify and continue a prior frontier. --seconds is a cooperative wall limit.
Usage: sep_bb_fast.py duty-models.json DUTY OUT.json.gz [--limit N] [--strong K]
"""
import argparse, ctypes, gzip, json, itertools, math, os, sys, time
from hashlib import sha256
from pathlib import Path
from tempfile import NamedTemporaryFile
import numpy as np
from fractions import Fraction as F
import highspy
from check_sep_bb import CHECKPOINT_RULES, CHECKPOINT_VERSION, verify
from close_fold import forms as close_forms, inequality as fold_inequality, supported as supports_fold
from close_projection import CloseProjection
import wide_fold
from wide_projection import WideProjection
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


def check_support(rows, dimension, support):
    """Check a rational Farkas support on integer rows by clearing denominators."""
    scale = math.lcm(*(y.denominator for y in support.values()))
    total = [0] * dimension
    rhs = 0
    for i, y in support.items():
        if y < 0:
            return False
        weight = y.numerator * (scale // y.denominator)
        coefficients, bound = rows[i]
        for j, coefficient in enumerate(coefficients):
            total[j] += weight * coefficient
        rhs += weight * bound
    return not any(total) and rhs < 0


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
    # Every solution denominator divides the determinant of the triangular block.
    scale = math.prod(abs(M[i][i]) for i in range(m))
    numerators = [0] * m
    for i in range(m - 1, -1, -1):
        total = scale * M[i][m] - sum(M[i][t] * numerators[t] for t in range(i + 1, m))
        numerators[i], remainder = divmod(total, M[i][i])
        if remainder or numerators[i] < 0:
            return None
    out = {j: F(y, scale) for j, y in zip(J, numerators) if y}
    return out if check_support(rows, n, out) else None


def slice_rows(lo, hi):
    out = [([0] * 6 + [1, -1, 0], -lo)]
    if hi is not None:
        out.append(([0] * 6 + [-1, 1, 0], hi))
    return out


def branch_row(rule, form, sign):
    if rule == 'fold':
        return fold_inequality(form, sign)
    if rule == 'wide_fold':
        return wide_fold.inequality(form, sign)
    return [-sign * coeff for coeff in form], -1


class LP:
    def __init__(self, rows, projection):
        self.projection = projection
        self.dimension = projection.dimension if projection else 9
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
        if self.projection:
            a, b = self.projection.project_row((a, b))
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
        if self.projection:
            point = self.projection.expand(point)
        return self.h.getInfo().objective_function_value, np.array(point), np.array(sol.row_dual)


class Search:
    def __init__(self, rows, limit, strong, rule, projection=None):
        self.src = rows
        self.projection = projection
        self.lp = LP(rows, projection)
        self.limit = limit
        self.strong = strong
        self.nodes = self.leaves = self.maxd = self.lps = 0
        self.rule = rule
        if rule == 'wide_fold':
            self.forms = list(wide_fold.forms())
            self.C = np.array(self.forms, float)
            lo, hi = np.array([wide_fold.FORBIDDEN[form[-1]] for form in self.forms], float).T
            self.center = (hi + lo) / 2
            self.radius = (hi - lo) / 2
        else:
            self.forms = list(close_forms()) if rule == 'fold' else SEPS
            negative = [branch_row(rule, form, -1) for form in self.forms]
            self.C = np.array([a for a, _ in negative], float)
            self.radius = np.array([-rhs for _, rhs in negative], float)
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
        if not check_support(rows, 9, y):
            raise RuntimeError('failed to lift exact Farkas certificate')
        return y

    def child_value(self, index, sign):
        self.lp.push(*branch_row(self.rule, self.forms[index], sign))
        self.lps += 1
        t, _, _ = self.lp.solve()
        self.lp.pop()
        return t

    def expand_node(self, node, srows, skeys, depth):
        if self.nodes >= self.limit:
            raise TimeoutError('node_limit')
        if time.monotonic() >= self.deadline:
            raise TimeoutError('time_limit')
        self.nodes += 1
        self.maxd = max(self.maxd, depth)
        self.lps += 1
        t, x, duals = self.lp.solve()
        if t > 1e-7:
            y = self.farkas(srows, duals)
            self.leaves += 1
            keys = [['src', i] for i in range(len(self.src))] + skeys
            node.clear()
            node['farkas'] = [[keys[i], str(v)] for i, v in sorted(y.items())]
            return
        if self.rule == 'wide_fold':
            v = np.abs(self.C @ x[:8] - self.center) / self.radius
        else:
            v = np.abs(self.C @ x) / self.radius
        used = {tuple(k[1]) for k in skeys if k[0] == self.rule}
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
        node.clear()
        node.update({self.rule: list(self.forms[ci]), 'pos': {'open': True}, 'neg': {'open': True}})
        self.pending.update((id(node['pos']), id(node['neg'])))

    def node(self, node, srows, skeys, depth):
        if id(node) not in self.pending:
            return
        if 'open' in node:
            self.expand_node(node, srows, skeys, depth)
        if 'farkas' not in node:
            rule = next(kind for kind in CHECKPOINT_RULES if kind in node)
            c = node[rule]
            for name, sign in (('pos', 1), ('neg', -1)):
                child = node[name]
                if id(child) not in self.pending:
                    continue
                row = branch_row(rule, c, sign)
                self.lp.push(*row)
                try:
                    self.node(child, srows + [row], skeys + [[rule, c, sign]], depth + 1)
                finally:
                    self.lp.pop()
        self.pending.remove(id(node))

    def run(self, tree, seconds):
        # Descendants come after parents. The reverse scan marks exactly the
        # open leaves and paths to them in a previously validated tree.
        descendants = [tree]
        for node in descendants:
            if 'pos' in node:
                descendants.extend((node['pos'], node['neg']))
        self.pending = set()
        for node in reversed(descendants):
            if 'open' in node or ('pos' in node and (
                    id(node['pos']) in self.pending or id(node['neg']) in self.pending)):
                self.pending.add(id(node))
        self.deadline = time.monotonic() + seconds if seconds is not None else math.inf
        self.node(tree, [], [], 0)


def write_tree(path, document):
    out = gzip.compress(json.dumps(document, separators=(',', ':')).encode(), mtime=0)
    with NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        scratch = Path(stream.name)
    try:
        scratch.write_bytes(out)
        os.link(scratch, path)  # publish all bytes together and refuse an existing file
    finally:
        scratch.unlink()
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
    p.add_argument('--wide-fold', action='store_true',
                   help='substitute the top-pair equality and branch on exact grouped intervals')
    p.add_argument('--slice', nargs=2, help='restrict to LO <= x8-x7 <= HI (integers; HI may be inf)')
    p.add_argument('--checkpoint', type=Path, help='save a new partial tree at a bounded stop')
    p.add_argument('--resume', type=Path, help='verify and reuse an earlier checkpoint')
    p.add_argument('--seconds', type=float, help='stop expanding nodes after this many seconds')
    a = p.parse_args()
    if a.seconds is not None and (not math.isfinite(a.seconds) or a.seconds <= 0):
        p.error('--seconds must be positive and finite')
    if a.checkpoint and a.checkpoint.resolve() == a.out.resolve():
        p.error('--checkpoint must differ from the certificate path')
    if a.checkpoint and a.checkpoint.exists():
        p.error('checkpoint path already exists')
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
    if a.wide_fold and (a.close_fold or a.project_close or not wide_fold.supported(d)):
        p.error('--wide-fold requires a wide duty with the checked top-pair equality')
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
    rule = 'wide_fold' if a.wide_fold else 'fold' if a.close_fold else 'sep'
    tree = {'open': True}
    prior = None
    if a.resume:
        prior_doc, prior = verify(a.models, a.resume, checkpoint=True)
        if ((prior_doc['duty'], prior_doc.get('slice')) != (a.duty, sl)
                or prior_doc['search_rule'] not in CHECKPOINT_RULES[rule]):
            p.error('checkpoint duty, slice or separation rule does not match this run')
        tree = prior_doc['tree']
    projection = WideProjection(rows) if a.wide_fold else CloseProjection(rows) if a.project_close else None
    search = Search(rows, a.limit, a.strong, rule, projection)
    t0 = time.monotonic()
    status = 'closed'
    stop_reason = None
    try:
        search.run(tree, a.seconds)
    except TimeoutError as exc:
        status, stop_reason = 'limit', str(exc)
    except LookupError:
        status = 'point'
    rec = {'duty': a.duty, 'slice': sl, 'word': d['word'], 'status': status, 'nodes': search.nodes,
           'leaves': search.leaves, 'lps': search.lps, 'max_depth': search.maxd, 'strong': a.strong,
           'rule': rule, 'candidate_forms': len(search.forms), 'lp_dimension': search.lp.dimension,
           'fallbacks': search.fallbacks, 'max_support': max(search.hint_sizes, default=0),
           'seconds': round(time.monotonic() - t0, 1)}
    if prior:
        rec['prior_tree_sha256'] = prior['tree_sha256']
        rec['prior_checked_leaves'] = prior['leaves']
    if stop_reason:
        rec['stop_reason'] = stop_reason
    hdr = {'models_sha256': MODELS_SHA, 'duty': a.duty, 'tree': tree}
    if sl is not None:
        hdr['slice'] = sl
    if status == 'closed':
        out = write_tree(a.out, hdr)
        rec['sha256'] = sha256(out).hexdigest()
        rec['bytes'] = len(out)
    elif a.checkpoint:
        out = write_tree(a.checkpoint, {**hdr, 'checkpoint_version': CHECKPOINT_VERSION, 'search_rule': rule})
        rec['checkpoint_sha256'] = sha256(out).hexdigest()
    if status == 'point':
        rec['point'] = search.point
    print(json.dumps(rec), flush=True)


if __name__ == '__main__':
    main()
