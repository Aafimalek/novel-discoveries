"""Necessary signed-discrepancy test for the canonical order-17 cases."""
from functools import lru_cache
from itertools import combinations
from cases import cases

VALUES=(-3,-1,1,3)

def signatures(a,case):
    E, masks, d = case
    delta = (2*a-4,) + tuple((2*k-5)*(1 if j<a else -1) for j,k in enumerate(d))
    near = [0]*5
    for u,v in E:
        if u<a:near[v+1]+=1
        if v>=a:near[u+1]+=1
    repeat = tuple(m.bit_count()-1 for m in masks if m.bit_count()>1)
    r = sum(d)-12
    assert sum(near)+sum(repeat)==r
    w2=-7*delta[0]-sum(delta[1:])
    assert w2%2==0
    w=w2//2
    need=sum(-x for x in delta)
    fixed=sum(near[j]*(delta[0]+delta[j]) for j in range(1,5))
    K=sum(abs(x)==3 for x in delta[1:])
    return delta,repeat,r,w,need,fixed,K

@lru_cache(None)
def repeated_weights(counts,muls,d0):
    if not muls:return frozenset({0})
    ret=set()
    for i,t in enumerate(VALUES):
        if counts[i]>0:
            left=counts[:i]+(counts[i]-1,)+counts[i+1:]
            ret.update((t+d0)*muls[0]+x for x in repeated_weights(left,muls[1:],d0))
    return frozenset(ret)

@lru_cache(None)
def achievable(W,n):
    if n==0:return frozenset({0})
    return frozenset(x+y for x in W for y in achievable(W,n-1))

def possibilities(a,case):
    delta,repeat,r,w,need,fixed,K=signatures(a,case)
    ans=[]
    for b in range(K,4):
        C=6-(a-2)**2-2*b
        if C<r:continue
        h=b-K
        for mn3 in range(h+1):
            p3=h-mn3
            for mn1 in range(13-h):
                p1=12-h-mn1
                counts=(mn3,mn1,p1,p3)
                if sum(t*k for t,k in zip(VALUES,counts))!=need:continue
                pool=list(delta[1:])+[t for t,k in zip(VALUES,counts) for _ in range(k)]
                W=tuple(sorted({x+y for x,y in combinations(pool,2)}))
                targets=achievable(W,C-r)
                if any(w-fixed-z0 in targets for z0 in repeated_weights(counts,repeat,delta[0])):
                    ans.append((b,counts))
    return tuple(ans)

if __name__=='__main__':
    for a in (1,2):
        result=[possibilities(a,c) for c in cases(a)]
        print(a,'removed',sum(not p for p in result), 'allowed cell/b',sum(len({b for b,_ in p}) for p in result))
        if a==1:
            print({i:sorted({b for b,_ in p}) for i,p in enumerate(result) if p})
        else:
            print([i for i,p in enumerate(result) if not p])
