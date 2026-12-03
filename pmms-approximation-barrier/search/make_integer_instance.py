import json, sys, numpy as np
from fractions import Fraction
from ortools.sat.python import cp_model
from lp_polish import all_allocs, evaluate
v = np.array(json.load(open(sys.argv[1]))); a = Fraction(sys.argv[2]); VMAX = int(sys.argv[3])
n, m = v.shape
masks = all_allocs(n, m)
_, br, blame = evaluate(v, masks)
md = cp_model.CpModel()
x = [[md.NewIntVar(1, VMAX, f"v{i}_{g}") for g in range(m)] for i in range(n)]
p, q = a.numerator, a.denominator
cons = set()
for k in range(masks.shape[0]):
    i, j, T = map(int, blame[k]); S = int(masks[k, i] | masks[k, j]); X = int(masks[k, i])
    cons.add((i, X, T)); cons.add((i, X, S & ~T))
for (i, X, T) in cons:
    md.Add(q * sum(x[i][g] for g in range(m) if X >> g & 1) <= p * sum(x[i][g] for g in range(m) if T >> g & 1))
mx = md.NewIntVar(1, VMAX, "mx")
for i in range(n):
    for g in range(m): md.Add(x[i][g] <= mx)
md.Minimize(mx)
s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = float(sys.argv[4]) if len(sys.argv) > 4 else 120; s.parameters.num_workers = 2
st = s.Solve(md)
print(s.StatusName(st), len(cons))
if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    sol = [[s.Value(x[i][g]) for g in range(m)] for i in range(n)]
    print(json.dumps(sol))
