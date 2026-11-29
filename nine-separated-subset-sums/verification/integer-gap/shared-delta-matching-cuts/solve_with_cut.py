#!/usr/bin/env python3
"""Shared-delta flip constraints for one exact nine-weight occupancy duty."""
import argparse, hashlib, json
from pathlib import Path
from collections import Counter

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('prior',type=Path);p.add_argument('earlier_result',type=Path)
p.add_argument('out',type=Path);p.add_argument('--solve',action='store_true')
p.add_argument('--candidate',type=Path)
p.add_argument('--cut',type=Path,required=True)
args=p.parse_args()
def load(path,sha=None):
    b=path.read_bytes()
    if sha:assert hashlib.sha256(b).hexdigest()==sha
    return json.loads(b)
r=args.prior
m=load(r/'nine149-wide-singleton-sieve-pilot/model-with-sieve.json','90255c3fa55b6a444e3542e16d194fb4b4989c52d2aa781a1f069fbf3e4402c3')
s=load(r/'nine149-wide-prefix-capacity-pilot/source-id000-m9.json','0579f3860262c7b1a883f54f6760ff09798cb324427aa3d09623e83e8fa23881')
base=m['rows'];upper=m['upper'][:];n=len(upper)
c0=m['cells'];cells=[tuple(c[:2]) for c in c0]
assert all(type(x) is int for c in cells for x in c)
mass=[m['variables'].index(f'cell[{i}] mass') for i in range(len(cells))]
assert all(upper[j]==1 for j in mass)
fixed_zero={j for aa,b,_ in base if b==0 and len(aa)==1 for j,a in aa if a>0}
active=[i for i,j in enumerate(mass) if j not in fixed_zero]
anchors={k:tuple(sorted(int(x)*s['orient'][k] for x in v)) for k,v in s['ranges'].items()}
S=anchors['1']; A=[v for k,v in anchors.items() if k!='1']
M0=max(x[0] for x in A);M1=max(x[1] for x in A)
assert n==560 and len(base)==1703 and S==(433,438) and (M0,M1)==(313,318)
tail=sorted((i for i in active if cells[i][1]>M1),key=lambda i:(cells[i][1],i))
modes=[None,*tail]; sel={i:n+j for j,i in enumerate(modes)}
upper += [1]*len(modes); rows=[]
def add(coeff,b,label):
    d=Counter()
    for j,a in coeff:d[j]+=a
    rows.append([sorted([j,a] for j,a in d.items() if a),b,label])
def model_check(x,r):
    return [label for ab,b,label in r if sum(x[i]*a for i,a in ab)>b]
def check(x,rows):
    assert len(x)==len(upper) and all(type(a) is int and 0<=a<=b for a,b in zip(x,upper))
    return model_check(x,rows)
# Exactly one top selector. The sentinel means all occupied upper endpoints are <=318.
add([(j,1) for j in sel.values()],1,'one top at most')
add([(j,-1) for j in sel.values()],-1,'one top at least')
for t,i in enumerate(tail):
    add([(sel[i],1),(mass[i],-1)],0,f'top {i} must be occupied')
    add([(mass[i],1),*((sel[j],-1) for j in tail[t:])],0,f'occupied {i} must not exceed top')
tags={}
for t in modes:
    lo,hi=(M0,M1) if t is None else (max(M0,cells[t][0]),max(M1,cells[t][1]))
    tags[t]=(max(0,S[0]-hi),S[1]-lo)
double=sorted({z for l,h in tags.values() for z in range(max(1,2*l),2*h+1)})
dvar={z:len(upper)+i for i,z in enumerate(double)}
upper += [1]*len(double)
add([(v,1) for v in dvar.values()],1,'one delta atom at most')
add([(v,-1) for v in dvar.values()],-1,'one delta atom at least')
for t,(l,h) in tags.items():
    add([(sel[t],1),*((v,-1) for z,v in dvar.items() if 2*l<=z<=2*h)],0,f'delta in top range {t}')
struct=len(rows)
items=[(mass[i],cells[i],f'cell {i}') for i in active]+[(None,v,f'anchor {k}') for k,v in anchors.items()]
for j,(mvar,(a,b),key) in enumerate(items):
    neighbors={z:[] for z in double}
    for k,(v,(c,d),_) in enumerate(items):
        if k==j:continue
        for z in double:
            if neighbors[z] is None:continue
            if any(2*l<=z<=2*h for l,h in ((a-d,b-c),(c-b,d-a),(a+c,b+d))):
                if v is None:neighbors[z]=None
                else:neighbors[z].append(v)
    groups={}
    for z,P in neighbors.items():
        if P is not None:groups.setdefault(tuple(P),[]).append(z)
    for P,atoms in groups.items():
        lhs=[*((dvar[z],1) for z in atoms),*((v,-1) for v in P)]
        if mvar is not None:lhs.append((mvar,1))
        add(lhs,int(mvar is not None),f'delta support for {key} at {atoms}')
old=load(args.earlier_result,'68557dfdfd9b80c08b23437f223f2913582c0461046fb593786fd1d64c9e2809')['integers']
assert len(old)==n+len(modes)
t=next(t for t in modes if old[sel[t]])
assert t==172
d0,d1=tags[t];assert (d0,d1)==(95,100)
cert={}
for z in range(2*d0,2*d1+1):
    w=old+[int(u==z) for u in double]
    assert not check(w,base+rows[:struct])
    failures=check(w,rows[struct:])
    # Reconstruct compatibility directly from occupied slots for this proof.
    present=[(iv,key) for j,iv,key in items if j is None or old[j]]
    isolated=[]
    for i,((a,b),name) in enumerate(present):
        if not any(i!=j and any(2*l<=z<=2*h for l,h in ((a-d,b-c),(c-b,d-a),(a+c,b+d)))
                   for j,((c,d),_) in enumerate(present)):
            isolated.append(name)
    assert failures and sorted(isolated)==sorted({
      f.split(' for ',1)[1].split(' at ',1)[0] for f in failures})
    cert[z]=isolated
allrows=base+rows
cut=load(args.cut)
assert cut['atom']==192 and cut['atomVariable']==dvar[192]
allrows.append([cut['coefficients'],cut['rhs'],'four odd components at delta 96'])

answer={'baseline_rows':len(base),'selector_rows':struct,'support_rows':len(rows)-struct,
        'variables':len(upper),'delta_atoms':len(double),'old_top':t,'old_profile_isolated_by_atom':cert}
args.out.mkdir(parents=True,exist_ok=True)
if args.solve:
    import numpy as np
    from scipy.optimize import milp,Bounds,LinearConstraint
    from scipy.sparse import coo_matrix
    import warnings
    ii=[];jj=[];vv=[];bb=[]
    for i,(co,b,_) in enumerate(allrows):
        bb.append(b)
        for j,a in co:ii.append(i);jj.append(j);vv.append(a)
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        out=milp(np.zeros(len(upper)),integrality=np.ones(len(upper)),bounds=Bounds(np.zeros(len(upper)),upper),
          constraints=LinearConstraint(coo_matrix((vv,(ii,jj)),shape=(len(allrows),len(upper))).tocsc(),-np.inf,bb),
          options={'threads':1,'parallel':False,'time_limit':45.0})
    candidate={'status':int(out.status),'integers':None}
    if out.x is not None and np.all(np.isfinite(out.x)):
        w=list(map(int,np.rint(out.x)))
        if not check(w,allrows):candidate['integers']=w
    args.candidate=args.out/'result.json'
    args.candidate.write_text(json.dumps(candidate,separators=(',',':'))+'\n')
if args.candidate:
    w=load(args.candidate)['integers']
    if w is not None:
        assert not check(w,allrows)
        t=next(t for t in modes if w[sel[t]])
        z=next(z for z,j in dvar.items() if w[j])
        answer['checked_candidate']={'top':t,'top_box':cells[t] if t is not None else None,'delta_atom_twice_representative':z}
    else:answer['checked_candidate']=None
(args.out/'summary.json').write_text(json.dumps(answer,indent=2)+'\n')
print(json.dumps(answer))
