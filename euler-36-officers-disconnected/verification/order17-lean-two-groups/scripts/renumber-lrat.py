#!/usr/bin/env python3
"""renumber-lrat.py ORIG.cnf TRIMMED.lrat CORE.cnf CORE.lrat

TRIMMED.lrat refers to the clause ids of ORIG.cnf (lrat-trim keeps them).  Write the
input rows it uses, in their original order, as CORE.cnf (ids 1..k) and the proof
with every id renumbered (inputs 1..k, lemmas k+1.. in order); deletions of rows that
are not in the core are dropped.  Rows are copied verbatim from ORIG.cnf.
"""
import sys
orig_p, trim_p, core_p, out_p = sys.argv[1:]
rows = [l for l in open(orig_p) if l.strip() and l[0] not in 'cp']
hdr = next(l for l in open(orig_p) if l.startswith('p')).split()
m = len(rows)
used = set()
with open(trim_p) as f:
    for l in f:
        p = l.split()
        if p[1] == 'd':
            continue
        z = p.index('0', 1)
        used.update(int(x) for x in p[z + 1:-1] if 0 < int(x) <= m)
order = sorted(used)
mp = {o: i for i, o in enumerate(order, 1)}
k = len(order); nxt = k
with open(core_p, 'w') as f:
    f.write(f'p cnf {hdr[2]} {k}\n'); f.writelines(rows[o - 1] for o in order)
with open(trim_p) as f, open(out_p, 'w') as g:
    for l in f:
        p = l.split()
        if p[1] == 'd':
            ids = [mp[int(x)] for x in p[2:-1] if int(x) in mp]
            if ids:
                g.write(f'{nxt} d {" ".join(map(str, ids))} 0\n')
            continue
        rid = int(p[0]); z = p.index('0', 1)
        nxt += 1; mp[rid] = nxt
        g.write(f'{nxt} {" ".join(p[1:z + 1])} {" ".join(str(mp[int(x)]) for x in p[z + 1:-1])} 0\n')
print('core rows', k, 'proof additions', nxt - k)
