"""Regenerate a min2_f17 CNF and drop the group-1 (0,1) degree-order clauses."""
import sys, runpy, hashlib
from pathlib import Path
src = Path(sys.argv[1]); case = sys.argv[2]; out = sys.argv[3]
sys.path.insert(0, str(src.parent))
import anchored_base as base
captured = {}
orig = base.build_encoding
def wrapped(*a, **k):
    r = orig(*a, **k); captured['D'] = r[3]; return r
base.build_encoding = wrapped
full = out + '.full'
sys.argv = [str(src), case, full]
runpy.run_path(str(src), run_name='__main__')
D = captured['D']
drop = {tuple([-D[1,0][d], D[1,1][d]]) for d in range(3,7)}
lines = open(full).read().splitlines()
hdr = lines[0].split(); body = lines[1:]
kept = [l for l in body if tuple(map(int, l.split()[:-1])) not in drop]
print(case, 'dropped', len(body)-len(kept), 'drop set', sorted(drop))
with open(out, 'w', newline='\n') as f:
    f.write(f'p cnf {hdr[2]} {len(kept)}\n'); f.write('\n'.join(kept)+'\n')
print(hashlib.sha256(open(full,'rb').read().replace(b'\r\n',b'\n')).hexdigest())
