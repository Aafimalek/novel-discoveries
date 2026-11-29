#!/usr/bin/env python3
"""Top-selector flip constraints for one exact nine-weight occupancy duty."""
import argparse, hashlib, json
from pathlib import Path
from collections import Counter

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('prior',type=Path);p.add_argument('earlier_result',type=Path)
p.add_argument('out',type=Path);p.add_argument('--solve',action='store_true')
p.add_argument('--candidate',type=Path)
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
struct=len(rows)
# Cell intervals are closed outward hulls. Equal upper endpoints are
# broken by index in the selector, not by a claim about actual magnitudes.
tags=[]
for t in modes:
    permitted= [i for i in active if cells[i][1]<=M1] if t is None else [
      i for i in active if (cells[i][1],i)<=(cells[t][1],t)]
    lo,hi=(M0,M1) if t is None else (max(M0,cells[t][0]),max(M1,cells[t][1]))
    d0,d1=max(0,S[0]-hi),S[1]-lo
    assert 0<=d0<=d1
    items=[(mass[i],cells[i],str(i)) for i in permitted]+[(None,v,k) for k,v in anchors.items()]
    for j,(mvar,(a,b),key) in enumerate(items):
        partners=[]
        for k,(var,(c,d),_) in enumerate(items):
            if k==j:continue
            # Pair of opposite absolute signs uses sum; same sign uses difference.
            if any(lo<=d1 and d0<=hi for lo,hi in ((a-d,b-c),(c-b,d-a),(a+c,b+d))):
                if var is None:break
                partners.append(var)
        else:
            lhs=[(sel[t],1),*((v,-1) for v in partners)]
            if mvar is not None:lhs.append((mvar,1))
            add(lhs,int(mvar is not None),f'flip top {t}, target {"anchor " if mvar is None else "cell "}{key}')
    tags.append([t,lo,hi,d0,d1])
def lift(x):
    t=max((i for i in tail if x[mass[i]]),key=lambda i:(cells[i][1],i),default=None)
    return x+[int(t==i) for i in modes],t
old=load(args.earlier_result,'4cdac79ed9276ee6e04dad4b3bc5e696a04f58fdcc100162598cec0b7b5fcd04')['integers'];x,oldtop=lift(old)
assert not check(x,base+rows[:struct])
bad=check(x,rows[struct:])
result={'baseline_rows':len(base),'candidate_tops':len(modes),'active_cells':len(active),
        'structure_rows':struct,'flip_rows':len(rows)-struct,'variables':len(upper),
        'older_top':oldtop,'older_violations':bad}
args.out.mkdir(parents=True,exist_ok=True)
if args.solve:
    import numpy as np
    from scipy.optimize import milp,Bounds,LinearConstraint
    from scipy.sparse import coo_matrix
    import warnings
    allrows=base+rows;ii=[];jj=[];vv=[];bb=[]
    for i,(co,b,_) in enumerate(allrows):
        bb.append(b)
        for j,a in co:ii.append(i);jj.append(j);vv.append(a)
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        out=milp(np.zeros(len(upper)),integrality=np.ones(len(upper)),bounds=Bounds(np.zeros(len(upper)),upper),
          constraints=LinearConstraint(coo_matrix((vv,(ii,jj)),shape=(len(allrows),len(upper))).tocsc(),-np.inf,bb),
          options={'threads':1,'parallel':False,'time_limit':28.0})
    cand={'solver_status':int(out.status),'integers':None}
    if out.x is not None and np.all(np.isfinite(out.x)):
        w=list(map(int,np.rint(out.x)))
        if not check(w,allrows):cand['integers']=w
    (args.out/'candidate.json').write_text(json.dumps(cand,separators=(',',':'))+'\n')
    args.candidate=args.out/'candidate.json'
if args.candidate:
    cand=load(args.candidate)
    if cand['integers'] is not None:
        w=cand['integers'];assert not check(w,base+rows)
        _,top=lift(w[:n])
        result['checked_candidate_top']=top
        result['checked_candidate_box']=cells[top] if top is not None else [M0,M1]
        result['checked_feasible']=True
        # This is a relaxation: a single common delta must at least admit a
        # perfect matching in the closed outward-hull compatibility graph.
        from fractions import Fraction as F
        from functools import lru_cache
        from itertools import combinations
        boxes=[cells[i] for i,j in enumerate(mass) if w[j]]+list(anchors.values())
        assert len(boxes)==32
        _,_,_,dl,dh=next(z for z in tags if z[0]==top)
        ps={dl,dh}; intervals={}
        for (i,(a,b)),(j,(c,d)) in combinations(enumerate(boxes),2):
            rr=[(max(l,dl),min(h,dh)) for l,h in ((a-d,b-c),(c-b,d-a),(a+c,b+d))
                if max(l,dl)<=min(h,dh)]
            if rr:intervals[i,j]=rr; ps.update(u for iv in rr for u in iv)
        end=sorted(ps); reps=[F(x) for x in end]+[F(x+y,2) for x,y in zip(end,end[1:])]
        largest=0; possible=[]; empty=[]
        for d in sorted(reps):
            adj=[0]*len(boxes)
            for (i,j),rr in intervals.items():
                if any(l<=d<=h for l,h in rr):
                    adj[i]|=1<<j;adj[j]|=1<<i
            if not all(adj):
                empty.append(str(d));continue
            @lru_cache(None)
            def matching(mask):
                if not mask:return True
                i=min((i for i in range(len(adj)) if mask>>i&1),
                      key=lambda i:(adj[i]&mask).bit_count())
                choices=adj[i]&mask
                while choices:
                    j=choices&-choices;choices^=j
                    if matching(mask^(1<<i)^j):return True
                return False
            if matching((1<<len(adj))-1):possible.append(str(d))
            largest=max(largest,matching.cache_info().currsize)
        result['common_delta_representatives']=len(reps)
        result['isolated_at_representatives']=empty
        result['perfect_matching_at_representatives']=possible
        result['largest_matching_memo']=largest
    else:result['checked_feasible']=False
(args.out/'summary.json').write_text(json.dumps(result,indent=2)+'\n')
(args.out/'mode-intervals.json').write_text(json.dumps(tags,separators=(',',':'))+'\n')
print(json.dumps(result))
