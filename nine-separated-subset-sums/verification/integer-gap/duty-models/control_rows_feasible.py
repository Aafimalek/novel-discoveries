#!/usr/bin/env python3
"""Non-vacuity control: each listed duty's rows (without separation) have an
exact rational point, which violates some separation vector.  The float LP
(SciPy) proposes a point maximizing the minimum slack; the point is rounded to
small denominators and then checked exactly in Fractions.
Usage: control_rows_feasible.py duty-models.json ID [ID ...]"""
import itertools, json, sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

doc = json.loads(open(sys.argv[1], 'rb').read())
SEPS = [v for v in itertools.product((-1, 0, 1), repeat=9) if any(v) and next(x for x in v if x) > 0]
for did in sys.argv[2:]:
    d = next(x for x in doc['duties'] if x['id'] == did)
    rows = [([F(a) for a in r], F(b)) for r, b in d['rows']]
    A = np.array([[float(a) for a in r] + [1.0] for r, _ in rows])
    b = np.array([float(z) for _, z in rows])
    c = np.zeros(10); c[-1] = -1
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(None, None)] * 9 + [(None, 1)], method='highs')
    best = None
    for den in (1, 2, 6, 12, 60, 360, 2520, 10 ** 6):
        x = [F(t).limit_denominator(den) for t in res.x[:9]]
        if all(sum(a * v for a, v in zip(r, x)) <= z for r, z in rows):
            best = x
            break
    assert best is not None, did
    viol = sum(1 for cc in SEPS if abs(sum(a * v for a, v in zip(cc, best))) < 1)
    print(json.dumps({'duty': did, 'rows_hold_exactly': True, 'x': [str(v) for v in best],
                      'separation_violations': viol}))
