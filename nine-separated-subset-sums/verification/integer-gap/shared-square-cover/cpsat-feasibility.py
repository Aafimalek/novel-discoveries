#!/usr/bin/env python3
"""Second-solver feasibility check of a pair-square relaxation with OR-Tools CP-SAT.

Rebuilds every row from the pinned inputs and a pair-square archive (via
pair-square.py), then asks CP-SAT for any 0/1 vector.  A returned vector is
re-checked exactly against every row and written as {"integers": [...]}.
An INFEASIBLE status is solver evidence only, not a certificate.
"""
import argparse
import gzip
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import time

HERE = Path(__file__).resolve().parent


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('prior', type=Path)
    p.add_argument('archive', type=Path)
    p.add_argument('--sha', required=True)
    p.add_argument('--seconds', type=float, default=600)
    p.add_argument('--workers', type=int, default=2)
    p.add_argument('--out', type=Path)
    args = p.parse_args()
    blob = args.archive.read_bytes()
    assert sha256(blob).hexdigest() == args.sha
    data = json.loads(gzip.decompress(blob))
    spec = importlib.util.spec_from_file_location('pair_square', HERE / 'pair-square.py')
    ps = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ps)
    M = ps.Model(args.prior, third=data.get('options', {}).get('third', False))
    state = {k: data.get(k, []) for k in ps.KINDS}
    rows = ps.all_rows(M, state)
    from ortools.sat.python import cp_model
    model = cp_model.CpModel()
    x = [model.NewIntVar(0, u, f'x{i}') for i, u in enumerate(M.upper)]
    for co, b, _ in rows:
        model.Add(sum(a * x[j] for j, a in co) <= b)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_workers = args.workers
    solver.parameters.random_seed = 2026
    t = time.time()
    status = solver.Solve(model)
    name = solver.StatusName(status)
    out = {'status': name, 'rows': len(rows), 'columns': len(M.upper), 'seconds': round(time.time() - t, 1),
           'archive_sha256': args.sha}
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        w = [int(solver.Value(v)) for v in x]
        bad = M.check(w, rows)
        out['exactly_feasible'] = not bad
        if not bad and args.out:
            args.out.write_text(json.dumps({'integers': w}))
    print(json.dumps(out))


if __name__ == '__main__':
    main()
