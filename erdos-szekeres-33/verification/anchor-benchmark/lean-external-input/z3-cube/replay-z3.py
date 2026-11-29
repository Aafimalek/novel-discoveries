"""Run one independent bounded SAT search by handing DIMACS clauses to libz3."""
from argparse import ArgumentParser
from ctypes import CDLL, POINTER, byref, c_bool, c_char_p, c_int, c_uint, c_void_p
from hashlib import sha256
from pathlib import Path

TARGET = "7f79b4e0e4186450489292b4cf823b75b0d85e7c70cae14d4ab0fbbf61cccd95"
p = ArgumentParser(description=__doc__)
p.add_argument("file", type=Path)
p.add_argument("--target", action="store_true", help="require exact ES33 parent bytes")
p.add_argument("--unit", action="append", type=int, default=[])
p.add_argument("--seconds", type=int, default=60, choices=range(1, 181), metavar="1..180")
p.add_argument("--library", default="libz3.so.4")
p.add_argument("--model", type=Path)
args = p.parse_args()
raw = args.file.read_bytes()
digest = sha256(raw).hexdigest()
if args.target and digest != TARGET:
    p.error("wrong ES33 parent hash")
header, *lines = raw.splitlines()
kind, form, nv, nc = header.split()
n, m = int(nv), int(nc)
if (kind, form) != (b"p", b"cnf") or n < 1 or m != len(lines):
    p.error("bad DIMACS dimensions")
if any(not 1 <= abs(u) <= n for u in args.unit):
    p.error("unit outside DIMACS range")

lib = CDLL(args.library)
P = c_void_p


def api(name, result, *params):
    f = getattr(lib, "Z3_" + name)
    f.argtypes, f.restype = params, result
    return f


mk_config = api("mk_config", P)
set_config = api("set_param_value", None, P, c_char_p, c_char_p)
mk_context = api("mk_context", P, P)
del_config = api("del_config", None, P)
get_version = api("get_full_version", c_char_p)
sort = api("mk_bool_sort", P, P)
sym = api("mk_int_symbol", P, P, c_int)
constant = api("mk_const", P, P, P, P)
negate = api("mk_not", P, P, P)
disjoin = api("mk_or", P, P, c_uint, POINTER(P))
falsity = api("mk_false", P, P)
mk_tactic = api("mk_tactic", P, P, c_char_p)
tactic_inc = api("tactic_inc_ref", None, P, P)
tactic_dec = api("tactic_dec_ref", None, P, P)
mk_solver = api("mk_solver_from_tactic", P, P, P)
add = api("solver_assert", None, P, P, P)
check = api("solver_check", c_int, P, P)
reason = api("solver_get_reason_unknown", c_char_p, P, P)
model = api("solver_get_model", P, P, P)
evaluate = api("model_eval", c_bool, P, P, P, c_bool, POINTER(P))
as_bool = api("get_bool_value", c_int, P, P)

cfg = mk_config()
set_config(cfg, b"timeout", str(args.seconds * 1000).encode())
ctx = mk_context(cfg)
del_config(cfg)
tactic = mk_tactic(ctx, b"sat")
tactic_inc(ctx, tactic)
solver = mk_solver(ctx, tactic)
api("solver_inc_ref", None, P, P)(ctx, solver)
tactic_dec(ctx, tactic)
bool_sort = sort(ctx)
pos = [None] + [constant(ctx, sym(ctx, i), bool_sort) for i in range(1, n+1)]
neg = [None] + [negate(ctx, v) for v in pos[1:]]


def row(line):
    v = [int(w) for w in line.split()]
    if not v or v[-1] != 0 or any(not 1 <= abs(l) <= n for l in v[:-1]):
        p.error("bad clause")
    return v[:-1]


def lit(l):
    return pos[l] if l > 0 else neg[-l]


for line in lines:
    r = row(line)
    add(ctx, solver, falsity(ctx) if not r else lit(r[0]) if len(r) == 1
        else disjoin(ctx, len(r), (P * len(r))(*(lit(l) for l in r))))
for u in args.unit:
    add(ctx, solver, lit(u))
print(f"Z3={get_version().decode()} sha256={digest} vars={n} rows={m} units={args.unit}", flush=True)
verdict = check(ctx, solver)
if verdict == 0:
    print("UNKNOWN", reason(ctx, solver).decode(), flush=True)
elif verdict == -1:
    print("UNSAT reported, no replayable proof requested", flush=True)
elif verdict == 1:
    vals = [None]
    mdl = model(ctx, solver)
    for v in pos[1:]:
        out = P()
        if not evaluate(ctx, mdl, v, True, byref(out)):
            raise RuntimeError("model evaluation failed")
        x = as_bool(ctx, out.value)
        if x not in (-1, 1):
            raise RuntimeError("non-Boolean model value")
        vals.append(x == 1)

    def agrees(l):
        return vals[abs(l)] == (l > 0)

    if not all(any(agrees(l) for l in row(line)) for line in lines) or not all(agrees(u) for u in args.unit):
        raise RuntimeError("model fails direct DIMACS replay")
    if args.model:
        with args.model.open("x", encoding="ascii") as out:
            out.write(" ".join(str(i if v else -i) for i, v in enumerate(vals) if i) + " 0\n")
    print("SAT; all DIMACS rows and units checked, not a geometric witness", flush=True)
else:
    raise RuntimeError(f"unexpected Z3 result {verdict}")
