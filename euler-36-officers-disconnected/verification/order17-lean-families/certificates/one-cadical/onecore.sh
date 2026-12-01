set -u
T=/var/tmp/claude-tools; F=/var/tmp/claude-families; O=/var/tmp/claude-one; mkdir -p $O; cd $O
exec > $O/pipeline.log 2>&1
date -u +%FT%TZ
echo "pin 64d28a8a15f4b6aab5d85e9c003bed14659127ad522b9f8155b5987cc9ac1b60"; sha256sum $F/one.noanchor.v2.cnf
python3 - <<'PY'
import sys
cnf='/var/tmp/claude-families/one.noanchor.v2.cnf'; lrat='/var/tmp/claude-families/one.noanchor.v2.lrat'
rows=[l for l in open(cnf) if l.strip() and not l.startswith(('c','p'))]
n=len(rows); used=set()
with open(lrat,'rb') as f:
    for line in f:
        p=line.split()
        if len(p)<2 or p[1]==b'd': continue
        z=p.index(b'0',1)  # end of clause literals
        for h in p[z+1:-1]:
            v=int(h)
            if 0<v<=n: used.add(v)
core=sorted(used)
print('inputs',n,'core clauses referenced',len(core))
hdr=open(cnf).readline().split()
with open('core.cnf','w') as g:
    g.write(f'p cnf {hdr[2]} {len(core)}\n'); g.writelines(rows[i-1] for i in core)
srt=sorted(core,key=lambda i:(len(rows[i-1].split()),i))
with open('sorted.cnf','w') as g:
    g.write(f'p cnf {hdr[2]} {len(core)}\n'); g.writelines(rows[i-1] for i in srt)
open('core-ids.txt','w').write('\n'.join(map(str,core))+'\n')
PY
sha256sum core.cnf sorted.cnf
/usr/bin/time -f "kissat elapsed_s=%e peak_rss_kib=%M" timeout 7200 nice -n 5 $T/kissat/build/kissat --plain --phase=0 -q sorted.cnf sorted.drat; echo "kissat exit=$?"
ls -la sorted.drat
/usr/bin/time -f "drat-trim elapsed_s=%e peak_rss_kib=%M" timeout 14400 $T/drat-trim/drat-trim sorted.cnf sorted.drat -L sorted.lrat -t 14000 | tr '\015' '\012' | grep -a "^s \|core\|lemmas\|resolution"
/usr/bin/time -f "lrat-check elapsed_s=%e" $T/drat-trim/lrat-check sorted.cnf sorted.lrat | grep -a "VERIFIED\|FAIL" | head -3
python3 -c "
a=h=0
for l in open('sorted.lrat'):
    p=l.split()
    if len(p)>1 and p[1]!='d':
        a+=1; z=p.index('0',1); h+=len(p)-z-2
print('LRAT additions',a,'hints',h)"
ls -la sorted.lrat; date -u +%FT%TZ
