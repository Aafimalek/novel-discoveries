from pathlib import Path
from collections import Counter
import sys
name=sys.argv[1]
orig=[tuple(map(int,r.split()[:-1])) for r in Path(name+'.cnf').read_text().splitlines()[1:]]
ids={}
def mapped(l):
 i=ids.setdefault(abs(l),len(ids)+1)
 return i if l>0 else -i
maporig=[tuple(mapped(l) for l in row) for row in orig]
sort=lambda seq:tuple(sorted(seq))
initial=[];learned=[]
for r in Path(name+'.drat').read_text().splitlines():
 t=r.split()
 if t[0]=='d':continue
 row=tuple(map(int,t[1 if t[0]=='i' else 0:-1]))
 if t[0]=='i':initial.append(row)
 else: learned.append(row)
assert learned and not learned[-1]
assert Counter(map(sort,initial))==Counter(map(sort,maporig)), (len(initial),len(maporig),next(iter((Counter(map(sort,initial))-Counter(map(sort,maporig))).items()),None))
for suffix,cs in [('input',maporig),('learned',learned)]:
 Path(name+'.'+suffix+'.cnf').write_text(f'p cnf {len(ids)} {len(cs)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in cs))
print(name,len(ids),len(initial),len(learned))
