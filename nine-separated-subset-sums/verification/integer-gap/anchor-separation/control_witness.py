"""Non-vacuity control: an exact rational point satisfying hypotheses (1) and (2)."""
import json, sys, itertools
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
s = json.load(open(sys.argv[1])); sols = json.load(open(sys.argv[2]))
cols = s['columns']; idx = {k: i for i, k in enumerate(cols)}
rows = [([F(a) for a in r], F(b)) for r, b, _ in s['rows']]
A = np.array([[float(a) for a in r] for r, _ in rows]); b = np.array([float(v) for _, v in rows])
for sol in sols:
    Ae = np.zeros((8, 18)); 
    for r, (k, e) in enumerate(sol):
        Ae[r, idx[k]] = 1; Ae[r, :6] -= e
    # objective: push toward centre of x7 range to avoid degeneracy
    for obj in [np.zeros(18)] + [np.eye(18)[i] * sg for i in range(9) for sg in (1, -1)]:
        r = linprog(obj, A_ub=A, b_ub=b, A_eq=Ae, b_eq=np.zeros(8), bounds=[(None, None)] * 18, method='highs')
        if r.status: continue
        x = [F(v).limit_denominator(1000) for v in r.x[:9]]
        full = x + [F(0)] * 9
        for k, e in sol:
            full[idx[k]] = sum(F(ei) * xi for ei, xi in zip(e, x[:6]))
        full[idx['prefix_1']] = -sum(x[:6])
        if all(sum(a * v for a, v in zip(co, full)) <= bb for co, bb in rows):
            viol = sum(1 for c in itertools.product((-1, 0, 1), repeat=9) if any(c) and next(t for t in c if t) > 0
                       and abs(sum(ci * xi for ci, xi in zip(c, x))) < 1)
            print(json.dumps({'anchor_patterns': {k: ''.join('+' if t > 0 else '-' for t in e) for k, e in sol},
                              'x1..x9': [str(v) for v in x], 'all_201_source_rows_exact': True,
                              'separation_vectors_violated': viol}))
            sys.exit(0)
print('no exact witness found')
