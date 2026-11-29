#!/usr/bin/env python3
"""Exact linear-extension audit of a downset-credit separation example."""
import json
from itertools import combinations_with_replacement

H=2
P=tuple(f'p{i}' for i in range(H))
X=tuple(f'x{i}' for i in range(6))
Y=tuple(f'y{i}' for i in range(6))
V=P+X+Y
rel={(u,v) for p in (P,X,Y) for u,v in zip(p,p[1:])}
rel |= {(P[-1],v) for v in X+Y}
rel |= {(Y[0],X[1]),(Y[0],X[4]),(Y[1],X[0]),(Y[1],X[1])}
for k in V:
    rel |= {(u,v) for u in V for v in V if (u,k) in rel and (k,v) in rel}
assert all((q,q) not in rel for q in V)
D={v:{u for u in V if u==v or (u,v) in rel} for v in V}
def credit(a,b):
    if a in D[b] or b in D[a]:return len(D[a])+len(D[b])
    return min(len(D[a]),len(D[b]))+len(D[a]|D[b])
def extensions(pre,remaining):
    if not remaining:
        yield pre
    for v in sorted(remaining):
        if D[v]-{v}<=set(pre):
            yield from extensions(pre+(v,),remaining-{v})
rank=[{v:i+1 for i,v in enumerate(e)} for e in extensions((),set(V))]
assert 0<len(rank)
for a,b in combinations_with_replacement(V,2):
    assert min(p[a]+p[b] for p in rank)==credit(a,b),(a,b)
old_misses=[]
proved=[]
for i,x in enumerate(X):
    for j,y in enumerate(Y):
        if (x,y) in rel or (y,x) in rel:continue
        L=P+X[:i]+Y[:j]
        if not all(D[v]<=set(L) for v in L):continue
        C=H+i+j+1
        A=next((k-j for k,v in enumerate(Y) if (x,v) in rel),len(Y)-j)
        B=next((k-i for k,v in enumerate(X) if (y,v) in rel),len(X)-i)
        assert A>0 and B>0
        gain,a,b=max((credit(a,b),a,b) for a,b in combinations_with_replacement(L,2))
        slack=gain-C
        assert A*B<=(A+B)*slack
        slack0=H-1+max(min(i,j),abs(i-j))
        if A*B>(A+B)*slack0:old_misses.append([i,j,A,B,slack0,slack])
        for p in rank:
            assert B*p[x]+A*p[y] <= (A+B)*(p[a]+p[b]),(i,j,p)
        proved.append({'heads':[i,j],'gate_increments':[A,B],'anchors':[a,b],'credit':gain})
assert old_misses==[[1,2,4,5,2,4]]
assert len(proved)==24
print(json.dumps({'extension_count':len(rank),'covered_head_pairs':len(proved),
                  'old_misses':old_misses,'anchors_at_old_miss':next(t for t in proved if t['heads']==[1,2])},sort_keys=True))
