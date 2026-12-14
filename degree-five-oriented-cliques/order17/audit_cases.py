from itertools import combinations, combinations_with_replacement, permutations, product
from collections import defaultdict
from cases import cases

def audit(a):
    # Independent order: fix the 12 nonempty columns before the internal graph.
    fixed_columns=defaultdict(list)
    for k in range(5):
        for big in combinations_with_replacement([3,5,6,7,9,10,11,12,13,14,15], k):
            if sum(x.bit_count()-1 for x in big)>4:continue
            heavy=[sum(bool(x & (1<<d)) for x in big) for d in range(4)]
            for x,y,z in product(range(5),repeat=3):
                w=12-k-x-y-z
                if w<0 or w>4:continue
                singles=(x,y,z,w)
                t=tuple(h+c for h,c in zip(heavy,singles))
                if max(t)>4:continue
                ms=tuple(sorted(big + (1,)*x + (2,)*y + (4,)*z + (8,)*w))
                fixed_columns[t].append(ms)
    ps=[u+v for u in permutations(range(a)) for v in permutations(range(a,4))]
    masks={p:[sum(1<<p[i] for i in range(4) if m&(1<<i)) for m in range(16)] for p in ps}
    norm=set()
    unordered=list(combinations(range(4),2))
    for n in range(3**6):
        e=[];deg=[0]*4;d0=[0]*4
        for u,v in unordered:
            t=n%3;n//=3
            if t==0:continue
            if t==2:u,v=v,u
            e.append((u,v));deg[u]+=1;deg[v]+=1
            if u<a:d0[u]+=1
            if v>=a:d0[v]+=1
        for c,Ms in fixed_columns.items():
            if any(x+y>4 for x,y in zip(deg,c)):continue
            d=[x+y for x,y in zip(d0,c)]
            if not all(1<=x<=4 for x in d):continue
            bt=sum(x in (1,4) for x in d)
            if sum(d)-12>6-(a-2)**2-2*bt:continue
            ee=[tuple(sorted((p[u],p[v]) for u,v in e)) for p in ps]
            emin=min(ee)
            P=[p for p,e1 in zip(ps,ee) if e1==emin]
            for m in Ms:
                mmin=min(tuple(sorted(masks[p][x] for x in m)) for p in P)
                norm.add((emin,mmin))
    expected=[(e,m) for e,m,d in cases(a)]
    assert len(expected)==len(set(expected)),a
    assert norm==set(expected),a
    print(a,len(norm),'anchor cases independently enumerated')

for a in (1,2):audit(a)
