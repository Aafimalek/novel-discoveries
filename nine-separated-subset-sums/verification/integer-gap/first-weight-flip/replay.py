#!/usr/bin/env python3
"""Exact first-weight flip cuts for the ID0/m=9 capacity relaxation."""
import argparse,hashlib,json
from fractions import Fraction
from pathlib import Path
P=argparse.ArgumentParser()
P.add_argument("prior",type=Path)
P.add_argument("out",type=Path)
P.add_argument("--bounded-solve",action="store_true")
P.add_argument("--check-result",type=Path)
a=P.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
r=a.prior
def load(p,sha=None):
    data=p.read_bytes()
    if sha: assert hashlib.sha256(data).hexdigest()==sha,p
    return json.loads(data)
pilot=r/"nine149-wide-singleton-sieve-pilot"
model=load(pilot/"model-with-sieve.json","90255c3fa55b6a444e3542e16d194fb4b4989c52d2aa781a1f069fbf3e4402c3")
old=load(pilot/"result.json")
g=load(r/"nine149-wide-prefix-capacity-pilot/source-id000-m9.json","0579f3860262c7b1a883f54f6760ff09798cb324427aa3d09623e83e8fa23881")
assert model["m"]==9 and model["orientation"]=="------+++" and len(model["rows"])==1703
def proofcheck(x,rows):
    assert len(x)==len(model["upper"])==560
    assert all(type(z) is int and 0<=z<=u for z,u in zip(x,model["upper"]))
    return [rhs-sum(c*x[j] for j,c in co) for co,rhs,_ in rows]
x=old["integers"]; assert min(proofcheck(x,model["rows"]))>=0
cells=[tuple(Fraction(z) for z in c[:2]) for c in model["cells"]]
anchors={k:tuple(sorted(Fraction(t)*g["orient"][k] for t in v)) for k,v in g["ranges"].items()}
assert anchors["1"]==(433,438)
assert max(hi for k,(_,hi) in anchors.items() if k!="1")==318
ids={k:i for i,k in enumerate(model["variables"])}
mass=[ids[f"cell[{i}] mass"] for i in range(len(cells))]
assert all(model["upper"][j]==1 for j in mass)
top=216; assert cells[top]==(426,426)
delta=(anchors["1"][0]-cells[top][1],anchors["1"][1]-cells[top][0])
assert delta==(7,12)
high=[j for j,(_,hi) in enumerate(cells) if hi>426]
def allowed(X,Y):
    xl,xh=X;yl,yh=Y
    return any(max(lo,delta[0])<=min(hi,delta[1])
        for lo,hi in [(xl-yh,xh-yl),(yl-xh,yh-xl),(xl+yl,xh+yh)])
rows=[]
def row(i,anchor):
    target=cells[i] if i is not None else anchors[anchor]
    if any(k!=anchor and allowed(target,y) for k,y in anchors.items()):return
    partners=[j for j,y in enumerate(cells) if j!=i and allowed(target,y)]
    co={}
    def add(j,z):co[mass[j]]=co.get(mass[j],0)+z
    add(top,1)
    if i is not None:add(i,1)
    for j in high+partners:add(j,-1)
    label=f"first flip from {'cell '+str(i) if i is not None else 'anchor '+anchor}"
    rows.append([sorted([j,z] for j,z in co.items() if z),int(i is not None),label])
for i in range(len(cells)):row(i,None)
for k in anchors:row(None,k)
sl=proofcheck(x,rows); bad=[r[2] for r,z in zip(rows,sl) if z<0]
assert bad==["first flip from cell 40"] and cells[40]==(82,82) and x[mass[top]]==1
print(f"Prior vector satisfies all 1703 rows; {len(rows)} necessary flip rows, violating {bad[0]}.")
(a.out/"cuts.json").write_text(json.dumps(rows,separators=(",",":"))+"\n")

if a.check_result:
    candidate=load(a.check_result)
    assert candidate["exact_feasible"] is True
    slacks=proofcheck(candidate["integers"],model["rows"]+rows)
    assert candidate["rows"]==len(slacks) and min(slacks)==candidate["min_slack"]>=0
    print(f"Exact checked feasible relaxation: 560 bounds and {len(slacks)} rows.")
    occupied=[(i,cells[i]) for i,j in enumerate(mass) if candidate["integers"][j]]
    i,topbox=max(occupied,key=lambda x:x[1][1])
    print(f"Maximum occupied upper endpoint: cell {i}, [{topbox[0]},{topbox[1]}].")

if a.bounded_solve:
    import numpy as np
    from scipy.optimize import milp,Bounds,LinearConstraint
    from scipy.sparse import coo_matrix
    import warnings
    total=model["rows"]+rows
    ii=[]; jj=[]; vv=[]; rhs=[]
    for i,(co,b,_) in enumerate(total):
        rhs.append(b)
        for j,z in co: ii.append(i);jj.append(j);vv.append(z)
    n=len(x)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        ret=milp(np.zeros(n),integrality=np.ones(n),bounds=Bounds(np.zeros(n),model["upper"]),
                 constraints=LinearConstraint(coo_matrix((vv,(ii,jj)),shape=(len(total),n)).tocsc(),np.full(len(total),-np.inf),rhs),
                 options={"time_limit":10.0,"threads":1,"parallel":False})
    out={"solver_status":int(ret.status),"exact_feasible":False}
    if ret.x is not None and np.all(np.isfinite(ret.x)):
        y=list(map(int,np.rint(ret.x)))
        ss=proofcheck(y,total)
        if min(ss)>=0:
            out.update(exact_feasible=True,integers=y,rows=len(total),min_slack=min(ss))
    (a.out/"result.json").write_text(json.dumps(out,sort_keys=True,indent=2)+"\n")
    print(f"Solver status {out['solver_status']}; exact feasible vector {out['exact_feasible']}; {len(total)} rows.")
    if not out["exact_feasible"]:print("No exact infeasibility certificate is claimed.")
