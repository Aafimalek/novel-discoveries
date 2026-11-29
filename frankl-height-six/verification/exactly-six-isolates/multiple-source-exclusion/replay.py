#!/usr/bin/env python3
"""Exact independent arithmetic check of the three quotient-rank regimes."""
def C(n): return n*(n-1)//2
def parts(n,lo=1):
    if not n:
        yield ()
    else:
        for e in range(lo,n+1):
            for tail in parts(n-e,e): yield (e,)+tail
def goodholes(x,lo):
    a=next((z for z in range(x+1) if 1+x+C(z)>=lo),None)
    return max(0,6-x+a) if a is not None else 0
count=[0]*3
minima=[None]*3
def audit(k,d,S,r,conn,v_extra):
    u=C(k)-S+k+8
    L=u+d+(2 if r==2 else 1)
    m=k+4-d-r
    w=max(0,L-3*k-5)
    v=max(4,(3*S+2*d-1)//(2*d),v_extra)
    g=max(0,C(v-2)-conn)
    p=goodholes(k+4,u)
    q=goodholes(k+2,u+2)
    margin=L+w*p+g*max(0,q-p)-(1+m+C(m))
    assert margin>=2,(k,d,S,r,margin)
    count[r]+=1
    minima[r]=margin if minima[r] is None else min(minima[r],margin)
for k in range(9,54):
    for d in range(2,6):
        for lost in range(5,(2*k*d)//3+1):
            if lost<=d*(d+3)//2: audit(k,d,lost,0,3*lost//2,0)
            audit(k,d,lost,2,3*lost//2,0)
        cap={2:1,3:6,4:6,5:10}[d]
        for es in parts(d):
            if es[-1]<2: continue
            through=sum(e*(e+3)//2 for e in es)
            for t in range(1,(k-1+cap)//3+1):
                lost=through+2*t
                if (len(es)==1 and 2*t>k-d-2) or 3*lost>2*k*d: continue
                audit(k,d,lost,1,lost+t-d-1,3*t-cap+1)
assert count==[1440,6983,12255] and minima==[2,2,2]
print(f'Exact cases by rank regime: {count}; total {sum(count)}; minimum margins {minima}.')
