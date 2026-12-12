from cases import cases
import itertools as it

def cubes(a,case):
    E,M,D=case
    F=set((u+1,v+1) for u,v in E)
    F|={(0,j) if j<=a else (j,0) for j in range(1,5)}
    F|={(i,j) if i<=a else (j,i) for j,m in enumerate(M,5) for i in range(1,5) if m>>(i-1)&1}
    p=[(i,j) for i,j in it.combinations(range(1,5),2) if (i<=a)==(j<=a)]
    def covered(T,i,j):
        return (i,j) in T or (j,i) in T or any(((i,k) in T and (k,j) in T) or ((j,k) in T and (k,i) in T) for k in range(17))
    def next_arc(T,u,v):
        pins=set()
        for i,j in ((u,v),(v,u)):
            for k in range(5,17):
                if ((i,k) in T) != ((k,j) in T):
                    arc=(k,j) if (i,k) in T else (i,k)
                    l,r=arc
                    if (r,l) in T:continue
                    z=l if l<=4 else r
                    # The yet-unpinned arc must be in the opposite continuation direction.
                    if (z<=a and l==z) or (z>a and r==z):continue
                    if any(sum(x in z for z in T)>=5 for x in arc):continue
                    pins.add(arc)
        return pins
    def go(T,extra,PP):
        pp=[x for x in PP if not covered(T,*x)]
        if not pp:
            yield tuple(sorted(extra));return
        cand=[next_arc(T,*x) for x in pp]
        options=min(cand,key=len)
        seen=set()
        for u,v in sorted(options):
            k=u if u>4 else v
            s=(u if u<=4 else -v, M[k-5], tuple(sorted((x if y==k else -y) for x,y in extra if k in (x,y))))
            if s in seen:continue
            seen.add(s)
            yield from go(T|{(u,v)},extra+[(u,v)],pp)
    return sorted(set(go(F,[],p)))

