"""Independent exact necessary tests for the relaxed occupancy vector."""
import json
from pathlib import Path
from functools import lru_cache
from itertools import combinations
import argparse
p=argparse.ArgumentParser()
p.add_argument("prior", type=Path)
p.add_argument("candidate", type=Path)
args=p.parse_args()
r=args.prior
m=json.loads((r/'nine149-wide-singleton-sieve-pilot/model-with-sieve.json').read_text())
s=json.loads((r/'nine149-wide-prefix-capacity-pilot/source-id000-m9.json').read_text())
x=json.loads(args.candidate.read_text())['integers']
assert x is not None
A={k:tuple(sorted(int(a)*s['orient'][k] for a in b)) for k,b in s['ranges'].items()}
slots=list(A.items())+[(f'cell {i}',tuple(c[:2])) for i,c in enumerate(m['cells'])
     if x[m['variables'].index(f'cell[{i}] mass')]]
assert len(slots)==32
S=A['1']; B=[b for k,b in slots if k!='1']
tops=list(zip(*(sorted([b[i] for b in B],reverse=True)[:2] for i in range(2))))
fourth=(tops[0][0]+tops[1][0]-S[1],tops[0][1]+tops[1][1]-S[0])
support=[name for name,(a,b) in slots if name!='1' and max(a,fourth[0])<=min(b,fourth[1])]
possible=[];nonisolated=[];odd_components={}
for z in range(2*max(0,S[0]-tops[0][1]),2*(S[1]-tops[0][0])+1):
    adj=[0]*32
    for (i,(_,(a,b))),(j,(_,(c,d))) in combinations(enumerate(slots),2):
        if any(2*l<=z<=2*h for l,h in ((a-d,b-c),(c-b,d-a),(a+c,b+d))):
            adj[i]|=1<<j;adj[j]|=1<<i
    if not all(adj):continue
    nonisolated.append(z)
    seen=set()
    odd=[]
    for start in range(32):
        if start in seen:continue
        comp={start}; todo=[start]; seen.add(start)
        while todo:
            i=todo.pop()
            for j in range(32):
                if (adj[i]>>j)&1 and j not in comp:comp.add(j); seen.add(j); todo.append(j)
        if len(comp)%2:odd.append([slots[i][0] for i in sorted(comp)])
    if odd:odd_components[z]=odd
    @lru_cache(None)
    def pm(M):
        if not M:return True
        i=min((k for k in range(32) if M>>k&1),key=lambda k:(adj[k]&M).bit_count())
        choices=adj[i]&M
        while choices:
            j=choices&-choices;choices^=j
            if pm(M^(1<<i)^j):return True
        return False
    if pm((1<<32)-1):possible.append(z)
print(json.dumps({'top_two_hulls':tops,'central_fourth_hull':fourth,'central_fourth_support':support,
                  'nonisolated_atoms':nonisolated,'perfect_matching_atoms':possible,'odd_components':odd_components}))
