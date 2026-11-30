#!/usr/bin/env python3
"""cube.py BASE.cnf OUT.cnf SPEC  -- append unit clauses. SPEC: comma list of g:a:f (exact freq)
or g:a:>=f / g:a:<=f, or raw ints prefixed r (e.g. r-1513)."""
import sys
def T(g,a,d): return 1513+36*g+6*a+(d-1)
base,out,spec=sys.argv[1:4]
units=[]
for item in spec.split(','):
    if not item: continue
    if item[0]=='r': units.append(int(item[1:])); continue
    g,a,f=item.split(':'); g=int(g); a=int(a)
    if f.startswith('>='):
        d=int(f[2:]); units.append(T(g,a,d))
    elif f.startswith('<='):
        d=int(f[2:]);
        if d<6: units.append(-T(g,a,d+1))
    else:
        d=int(f)
        if d>=1: units.append(T(g,a,d))
        if d<6: units.append(-T(g,a,d+1))
lines=open(base).read().split('\n')
h=lines[0].split(); nv,nc=int(h[2]),int(h[3])
body=[l for l in lines[1:] if l.strip()]
with open(out,'w') as f:
    f.write(f"p cnf {nv} {nc+len(units)}\n")
    f.write('\n'.join(body)+'\n')
    for u in units: f.write(f"{u} 0\n")
print(out,len(units))
