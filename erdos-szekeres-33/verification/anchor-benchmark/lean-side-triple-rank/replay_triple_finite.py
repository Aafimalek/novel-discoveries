#!/usr/bin/env python3
"""Check arithmetic triple ranks against small exact production dictionaries."""
from itertools import combinations
from math import comb

def side_width(cup,a,b,c):
    return (c-b if cup else b-a)+2

N=I=0
for n in range(13):
    pts=range(n)
    for A in range(10):
        for B in range(10):
            rank=comb(n,3)
            for cup,L in ((False,A),(True,B)):
                pairs=list(combinations(pts,2))
                triples=list(combinations(pts,3))
                totalpair=sum(max(0,min(L,c-a+1)-1) for a,c in pairs)
                actualpair=sum(len(range(2,min(L,c-a+1)+1)) for a,c in pairs)
                base=rank+totalpair
                actual=rank+actualpair
                pref=0
                for a,b,c in triples:
                    h=min(L,side_width(cup,a,b,c))
                    for d in range(4,h+1):
                        actual+=1
                        assert actual==base+pref+(d-4)+1
                        I+=1
                    pref+=max(0,h-3)
                assert actual==base+pref
                rank=actual
            N+=1
print(f"Independent guarded triple-ID check: {I} keys in {N} instances, n=0..12, A,B=0..9.")
