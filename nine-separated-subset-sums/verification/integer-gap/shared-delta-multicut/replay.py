#!/usr/bin/env python3
"""Shared-delta flip constraints for one exact nine-weight occupancy duty."""
import argparse, hashlib, json
from pathlib import Path
from collections import Counter

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('prior',type=Path);p.add_argument('earlier_result',type=Path)
p.add_argument('out',type=Path);p.add_argument('--solve',action='store_true')
p.add_argument('--candidate',type=Path)
p.add_argument('--seed',type=Path,action='append',required=True)
p.add_argument('--seconds',type=float,default=26)
p.add_argument('--rounds',type=int,default=2)
audit_mode=p.add_mutually_exclusive_group()
audit_mode.add_argument('--audit',type=Path)
audit_mode.add_argument('--resume-audit',type=Path,help='verify all previous cuts before solving')
args=p.parse_args()
if args.resume_audit and not args.solve:
    p.error('--resume-audit requires --solve')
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
from functools import lru_cache
from itertools import combinations
F={i for i,(v,_,_) in enumerate(items) if v is None}
def occupied(x):
    return F | {i for i,(v,_,_) in enumerate(items) if v is not None and x[v]}
def activated(x):
    t,=(t for t in modes if x[sel[t]])
    z,=(z for z,j in dvar.items() if x[j])
    return t,z
@lru_cache(None)
def graph(z):
    E=[set() for _ in items]
    for (i,(_,(a,b),_)),(j,(_,(c,d),_)) in combinations(enumerate(items),2):
        if any(2*l<=z<=2*h for l,h in ((a-d,b-c),(c-b,d-a),(a+c,b+d))):
            E[i].add(j);E[j].add(i)
    return E
def components(E,R):
    R=set(R)
    while R:
        w=min(R);R.remove(w);C={w};Q=[w]
        while Q:
            for j in sorted(E[Q.pop()]&R):
                R.remove(j);C.add(j);Q.append(j)
        yield C
def barriers(E,X):
    odd=[C for C in components(E,X) if len(C)%2]
    if odd:return set(),odd
    @lru_cache(None)
    def best(A):
        if not A:return 0
        i=min(A,key=lambda i:(len(E[i]&A),i))
        R=A-{i};m=best(R)
        for j in sorted(E[i]&R):
            m=max(m,1+best(R-{j}))
            if m*2==len(A):break
        return m
    X=frozenset(X); v=best(X)
    if 2*v==len(X):return None
    D={i for i in X if best(X-{i})==v}
    T=set.union(set(),*(E[i] for i in D))&X-D
    odd=[C for C in components(E,X-T) if len(C)%2]
    assert len(odd)>len(T)
    return T,odd

def verify_witness(w):
    z=w['atom']; E=graph(z); co=[set(c) for c in w['odd']]
    assert co and all(len(c)%2 and min(c)>=0 and max(c)<len(items) for c in co)
    U=set.union(*co)
    assert sum(map(len,co))==len(U) and all(not(E[i]&(U-c)) for c in co for i in c)
    V=set.union(*(E[i] for i in U))-U
    row=sorted([[items[i][0],1] for i in U-F] +
               [[items[i][0],-1] for i in V-F]+[[dvar[z],len(co)]])
    rhs=len(U-F)+len(V&F)
    out=[row,rhs]
    assert w['row']==out
    return out

records=[]; seen=set(); rounds=[]
def add_profile(x):
    t,z0=activated(x);lo,hi=tags[t]
    X=occupied(x)
    assert len(X)==32
    checks=[]
    for z in (z for z in double if 2*lo<=z<=2*hi):
        E=graph(z);b=barriers(E,X)
        if b is None:
            checks.append([z,0,0]);continue
        T,odd=b
        checks.append([z,len(T),len(odd)])
        if T: batches=[odd]
        else: batches=[odd,*([[c] for c in odd] if len(odd)>1 else [])]
        for co in batches:
            U=set.union(*co)
            V=set.union(*(E[i] for i in U))-U
            q=len(co)
            row=sorted([[items[i][0],1] for i in U-F]+
                       [[items[i][0],-1] for i in V-F]+[[dvar[z],q]])
            rhs=len(U-F)+len(V&F)
            assert q-len(V&X)>0
            if len(U)==1:continue # singleton support is already installed.
            w={'atom':z,'odd':[sorted(c) for c in co],'row':[row,rhs]}
            verify_witness(w)
            k=json.dumps(w['row'],separators=(',',':'))
            if k in seen:continue
            seen.add(k);records.append(w)
            allrows.append([row,rhs,f'matching cut {len(records)}'])
    top=None if t is None else list(cells[t])
    return {'top':top,'selected_atom':z0,'checks':checks,
            'selected_matchable':any(z==z0 and q==0 for z,_,q in checks)}

for seed in args.seed:
    x=load(seed)['integers']
    assert not check(x,base+rows)
    prior=len(records); rec=add_profile(x);rec['new_cuts']=len(records)-prior
    rounds.append({'seed':seed.name,'result':rec})

args.out.mkdir(parents=True,exist_ok=True)
if args.audit or args.resume_audit:
    saved=load(args.audit or args.resume_audit)
    for expected in saved['trials']:
        if 'seed' in expected:continue
        x=expected['integer_candidate']
        if x is not None:
            assert not check(x,allrows)
            prior=len(records);got=add_profile(x);got['new_cuts']=len(records)-prior
            assert got==expected['result']
    assert records==saved['cuts'] and rounds==saved['trials'][:len(rounds)]
    print(f"Exact replay verified {len(records)} cut rows.")
    if args.audit:
        raise SystemExit
    rounds=saved['trials']

if args.solve:
    import numpy as np
    from scipy.optimize import milp,Bounds,LinearConstraint
    from scipy.sparse import coo_matrix
    import warnings
    start=sum('round' in r for r in rounds)
    for q in range(start,start+args.rounds):
        ii=[];jj=[];vv=[];bb=[]
        for i,(co,b,_) in enumerate(allrows):
            bb.append(b)
            for j,a in co:ii.append(i);jj.append(j);vv.append(a)
        with warnings.catch_warnings():
            warnings.simplefilter('ignore')
            sol=milp(np.zeros(len(upper)),integrality=np.ones(len(upper)),bounds=Bounds(np.zeros(len(upper)),upper),
                constraints=LinearConstraint(coo_matrix((vv,(ii,jj)),shape=(len(allrows),len(upper))).tocsc(),-np.inf,bb),
                options={'threads':1,'parallel':False,'time_limit':args.seconds})
        x=None
        if sol.x is not None and np.all(np.isfinite(sol.x)):
            w=list(map(int,np.rint(sol.x)))
            if not check(w,allrows):x=w
        rec={'round':q+1,'status':int(sol.status),'integer_candidate':x}
        if x is not None:
            prior=len(records);got=add_profile(x);got['new_cuts']=len(records)-prior
            rec['result']=got
        rounds.append(rec)
        if x is None or rec['result']['selected_matchable'] or not rec['result']['new_cuts']:break
(args.out/'rounds.json').write_text(json.dumps({'trials':rounds,'cuts':records},separators=(',',':'))+'\n')
for r in rounds:
    print(json.dumps({k:v for k,v in r.items() if k!='integer_candidate'}))
print('cut rows:',len(records))
