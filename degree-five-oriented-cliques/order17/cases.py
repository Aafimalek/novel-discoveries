import itertools as it
from functools import lru_cache
@lru_cache(None)
def columns(counts):
    # First choose the multi-hit columns. Singles fill the remainders.
    extra=sum(counts)-12
    if extra<0:return ()
    masks=[m for m in range(1,16) if m.bit_count()>1]
    def go(start,e,c,ms):
        if e==0:
            yield tuple(sorted(ms+sum(([1<<i]*c[i] for i in range(4)),[])))
            return
        for z in range(start,len(masks)):
            m=masks[z]; w=m.bit_count()-1
            if w>e:continue
            cc=[v-((m>>i)&1) for i,v in enumerate(c)]
            if min(cc)>=0: yield from go(z,e-w,cc,ms+[m])
    return tuple(go(0,extra,counts,[]))

def cases(a):
    perms=[p+q for p in it.permutations(range(a)) for q in it.permutations(range(a,4))]
    pairs=list(it.combinations(range(4),2))
    for orient in it.product(range(3),repeat=6):
        E=tuple(sorted((i,j) if t==1 else (j,i) for (i,j),t in zip(pairs,orient) if t))
        ep=[tuple(sorted((p[i],p[j]) for i,j in E)) for p in perms]
        if min(ep)<E:continue
        sym=[p for p,pe in zip(perms,ep) if pe==E]
        fixed=tuple(sum(i==u for u,v in E) if i<a else sum(i==v for u,v in E) for i in range(4))
        opp=tuple(sum(i==v for u,v in E) if i<a else sum(i==u for u,v in E) for i in range(4))
        for ds in it.product(*(range(max(1,f),min(4,4-o)+1) for f,o in zip(fixed,opp))):
            b=sum(c in (1,4) for c in ds)
            r=sum(ds)-12
            if r<0 or r>6-(a-2)**2-2*b:continue
            for ms in columns(tuple(d-f for d,f in zip(ds,fixed))):
                if any(tuple(sorted(sum(1<<p[i] for i in range(4) if m>>i&1) for m in ms))<ms for p in sym):continue
                yield E,ms,ds

if __name__=='__main__':
    from collections import Counter
    for a in (1,2):
        print(a,Counter(sum(d in (1,4) for d in ds) for E,ms,ds in cases(a)))
