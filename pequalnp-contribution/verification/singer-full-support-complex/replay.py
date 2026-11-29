#!/usr/bin/env python3
"""Exact Singer support complex and constructive completion cross-check."""
from itertools import combinations
from math import comb
import json
U=(1<<13)-1
D=(0,1,3,9)
lines=[sum(1<<((d+l)%13) for d in D) for l in range(13)]
assert all(m.bit_count()==4 for m in lines)
assert all(sum(bool(L & (1<<p)) for L in lines)==4 for p in range(13))
assert all((a&b).bit_count()==1 for a,b in combinations(lines,2))
assert all(sum((L>>a&1) and (L>>b&1) for L in lines)==1 for a,b in combinations(range(13),2))
def mask(I):
    return sum(1<<i for i in I)
def quad(P):
    return P.bit_count()==4 and all((P&L).bit_count()<=2 for L in lines)
def disjoint(P):
    return [i for i,L in enumerate(lines) if not P&L]
support={}
for Q in combinations(range(13),4):
    P=mask(Q)
    if not quad(P):continue
    M=disjoint(P);assert len(M)==3 and not lines[M[0]]&lines[M[1]]&lines[M[2]]
    H=(P>>1)|((mask(M)>>1)<<12)
    s=H
    while True:
        support[s]=Q
        if not s:break
        s=(s-1)&H
assert sum(quad(mask(Q)) for Q in combinations(range(13),4))==234
def complete(P,chosen):
    avail=disjoint(P)
    assert set(chosen)<=set(avail)
    for J in combinations(avail,3):
        if set(chosen)<=set(J) and not lines[J[0]]&lines[J[1]]&lines[J[2]]:
            Q=U^(lines[J[0]]|lines[J[1]]|lines[J[2]])
            assert quad(Q) and Q&P==P
            return Q
    raise AssertionError((P,chosen))
N=0; counts=[[0]*4 for _ in range(5)]
for i in range(5):
    for j in range(4):
        for X in combinations(range(1,13),i):
            P=mask(X)
            for J in combinations(range(1,13),j):
                N+=1
                legal=all((P&L).bit_count()<=2 for L in lines)
                legal=legal and all(not P&lines[l] for l in J)
                legal=legal and (j<3 or not lines[J[0]]&lines[J[1]]&lines[J[2]])
                w=(P>>1)|((mask(J)>>1)<<12)
                assert legal==(w in support),(X,J)
                if legal:
                    complete(P,J)
                    counts[i][j]+=1
assert len(support)==sum(map(sum,counts))==6754
assert N==sum(comb(12,k) for k in range(5))*sum(comb(12,k) for k in range(4))==237406
assert all(any((mask(X)&L).bit_count()>=3 for L in lines) for X in combinations(range(1,13),5))
print(json.dumps({'quadrangles':234,'point_line_profiles_checked':N,'extendable':len(support),'by_point_and_line_size':counts}))
