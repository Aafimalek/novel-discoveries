"""Reconcile evidence by exact parent cells, without adding raw case totals."""
from pathlib import Path
from collections import defaultdict
import json
from cases import cases
from weighted import possibilities

P=Path(__file__).resolve().parent
pats={(a,i):r for a in (1,2) for i,r in enumerate(cases(a))}
src=json.loads((P/'case-evidence.json').read_text())
R=defaultdict(set)
for k in ('unit','base','strong'):
    for a,i in src[k]:
        if (a,i) not in pats:raise ValueError('unknown evidence key')
        R[a,i].add(k)
for a,i in [(1,6),(1,46)]:
    R[a,i].add('specialized 1-out argument')
for (a,i),p in pats.items():
    if not possibilities(a,p):R[a,i].add('weighted')
first={(x['a'],x['case'],x['b']) for x in src['first']}
assert len(first)==52 and all(x['result']=='replayed' for x in src['first'])
second=defaultdict(set)
for x in src['second']:
    assert x['result']=='unsat_lrat_checked' and x['returncode']==20
    second[x['a'],x['case'],x['b']].add(x['cube'])
assert sum(map(len,second.values()))==26
hard=defaultdict(set)
for l in (P.parent/'hard'/'split-jobs.txt').read_text().splitlines():
    a,i,b,c=map(int,l.split())
    hard[a,i,b].add(c)
assert dict(second)==dict(hard)
branches=defaultdict(set)
for line in (P.parent/'hosted'/'hard-jobs.txt').read_text().splitlines():
    a,i,b=map(int,line.split())
    branches[a,i].add(b)
assert len(branches)==33
for (a,i),bset in branches.items():
    assert bset=={b for b,_ in possibilities(a,pats[a,i])}
    if all((a,i,b) in first or (a,i,b) in second for b in bset):
        R[a,i].add('hosted')
left=sorted(set(pats)-set(R))
expected=[tuple(map(int,l.split())) for l in (P/'missing-parents.txt').read_text().splitlines()]
assert left==expected
print(f'{len(R)} of {len(pats)} parent patterns accounted for; {len(left)} to check')
print(left)
