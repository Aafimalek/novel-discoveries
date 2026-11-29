"""Independently reconstruct an odd-component cut for a relaxation candidate."""
import argparse
import json
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("replay", type=Path)
p.add_argument("prior", type=Path)
p.add_argument("old_candidate", type=Path)
p.add_argument("current_candidate", type=Path)
p.add_argument("out", type=Path)
a = p.parse_args()
sys.argv = [str(a.replay), str(a.prior), str(a.old_candidate), str(a.out)]
ns = run_path(str(a.replay))
items, dvar = ns['items'], ns['dvar']
x = json.loads(a.current_candidate.read_text())['integers']
assert not ns['check'](x,ns['allrows'])
z, = [delta for delta,j in dvar.items() if x[j]]
assert z in (192,200)
adj = [set() for _ in items]
for i,j in combinations(range(len(items)),2):
    _,(a0,a1),_ = items[i]
    _,(b0,b1),_ = items[j]
    if any(lo <= z <= hi for lo,hi in [
        (2*(a0-b1),2*(a1-b0)),(2*(b0-a1),2*(b1-a0)),(2*(a0+b0),2*(a1+b1))
    ]):
        adj[i].add(j)
        adj[j].add(i)
F = {i for i,(v,_,_) in enumerate(items) if v is None}
X = {i for i,(v,_,_) in enumerate(items) if v is None or x[v]}
rem = X.copy()
odd = []
while rem:
    start = min(rem)
    rem.remove(start)
    cc = {start}
    work = [start]
    while work:
        for j in sorted(adj[work.pop()] & rem):
            rem.remove(j)
            cc.add(j)
            work.append(j)
    if len(cc)%2:
        odd.append(cc)
assert sorted(map(len,odd)) == {192:[3,3,3,13],200:[5,9]}[z]
U = set.union(*odd)
V = set.union(*(adj[i] for i in U))-U
assert not (V & X)
q = len(odd)
coeff = sorted([[items[i][0],1] for i in U-F] +
               [[items[i][0],-1] for i in V-F] + [[dvar[z],q]])
rhs = len(U-F) + len(V&F)
assert rhs == {192:16,200:10}[z] and sum(x[v]*c for v,c in coeff) == rhs+q
def names(xs):
    return [items[i][2] for i in sorted(xs)]
row = dict(atom=z,atomVariable=dvar[z],components=[names(cc) for cc in odd],
           omitted=names(V),rhs=rhs,coefficients=coeff,violation=q)
(a.out/'cut.json').write_text(json.dumps(row,indent=2)+'\n')
print(json.dumps(row))
