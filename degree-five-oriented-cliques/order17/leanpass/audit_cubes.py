"""Independent finite coverage audit, including normalization within masks."""
from collections import defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
from cases import cases
from cube import cubes

def coverage(a,i):
    c=list(cases(a))[i]
    E,M,D=c
    fixed={(u+1,v+1) for u,v in E}
    fixed.update((0,j) if j<=a else (j,0) for j in range(1,5))
    fixed.update((u,k) if u<=a else (k,u) for k,m in enumerate(M,5)
                 for u in range(1,5) if (m>>(u-1))&1)
    goals=[(u,v) for u,v in combinations(range(1,5),2) if (u<=a)==(v<=a)]
    path_options=[]
    for u,v in goals:
        options=[]
        for w in range(17):
            if w in (u,v):continue
            for x,y in ((u,v),(v,u)):
                path=[(x,w),(w,y)]
                missing=[e for e in path if e not in fixed]
                if not missing:options.append(frozenset());continue
                if w<5:continue
                if len(missing)!=1:continue
                q,r=missing[0]
                if (r,q) in fixed:continue
                options.append(frozenset(missing))
        if (u,v) in fixed or (v,u) in fixed:options.append(frozenset())
        path_options.append(set(options))
    blocks=defaultdict(list)
    for k,m in enumerate(M,5):blocks[m].append(k)
    # Canonicalize explicit signatures of outside vertices, not the incrementally
    # chosen representatives. A normalized cube implies coverage on its own.
    def signature(S):
        return tuple(tuple(sorted(tuple(sorted(x if x<5 else -y for x,y in S if k in (x,y)))
                                 for k in members)) for members in blocks.values())
    published=[set(x) for x in cubes(a,c)]
    for cube in published:
        assert all(any(z<=cube for z in opts) for opts in path_options)
    def covers(S):
        for C in published:
            if all(any(all({e for e in C if k in e}
                           <= {(x if x<5 else k,y if y<5 else k) for x,y in S if v in (x,y)}
                           for k,v in zip(B,order)) for order in permutations(B))
                   for B in blocks.values()):
                return True
        return False
    checked=set()
    for T in product(*path_options):
        S=set().union(*T)
        combined=fixed|S
        if any((y,x) in combined for x,y in combined):continue
        if any(sum(v in e for e in combined)>5 for v in range(17)):continue
        sig=signature(S)
        if sig in checked:continue
        assert covers(S),(a,i,S)
        checked.add(sig)
    return len(published),len(checked)

if __name__=='__main__':
    for a,i in sorted({tuple(map(int,l.split()[:2])) for l in Path(__file__).parent.parent.joinpath("hard","unresolved.txt").read_text().splitlines()}):
        print(a,i,*coverage(a,i))
