#!/bin/bash
# usage: core.sh NAME   (NAME.cnf in /var/tmp/claude-case3/cnf)
set -u
T=/var/tmp/claude-tools; N=$1; O=/var/tmp/claude-case3/sat/$N; mkdir -p $O; cd $O
exec > $O/pipeline.log 2>&1
date -u +%FT%TZ; echo "first pass options: ${FIRST_PASS_OPTS---plain} (its DRAT only yields core1; the final proof is --plain)"; cp /var/tmp/claude-case3/cnf/$N.cnf orig.cnf; sha256sum orig.cnf; head -1 orig.cnf
sortcore () { python3 - "$1" "$2" <<'PY'
import sys
src,dst=sys.argv[1:]
rows=[l for l in open(src) if l.strip() and not l.startswith(('c','p'))]
hdr=open(src).readline().split()
srt=sorted(range(len(rows)),key=lambda i:(len(rows[i].split()),i))
open(dst,'w').write(f'p cnf {hdr[2]} {len(rows)}\n'+''.join(rows[i] for i in srt))
PY
}
/usr/bin/time -f "kissat full elapsed_s=%e peak_rss_kib=%M" timeout 14400 nice -n 10 $T/kissat/build/kissat ${FIRST_PASS_OPTS---plain} -q orig.cnf orig.drat; echo "kissat exit=$?"; ls -la orig.drat
/usr/bin/time -f "drat-trim core1 elapsed_s=%e peak_rss_kib=%M" timeout 20000 nice -n 10 $T/drat-trim/drat-trim orig.cnf orig.drat -c core1.cnf -t 19000 | tr '\015' '\012' | grep -a "^s \|core\|lemmas"
rm -f orig.drat; head -1 core1.cnf
sortcore core1.cnf s1.cnf
/usr/bin/time -f "kissat s1 elapsed_s=%e peak_rss_kib=%M" timeout 14400 nice -n 10 $T/kissat/build/kissat --plain --phase=0 -q s1.cnf s1.drat; echo "kissat exit=$?"; ls -la s1.drat
/usr/bin/time -f "drat-trim core2 elapsed_s=%e peak_rss_kib=%M" timeout 20000 nice -n 10 $T/drat-trim/drat-trim s1.cnf s1.drat -c core2.cnf -t 19000 | tr '\015' '\012' | grep -a "^s \|core\|lemmas"
rm -f s1.drat; head -1 core2.cnf
sortcore core2.cnf sorted.cnf; sha256sum sorted.cnf
/usr/bin/time -f "kissat sorted elapsed_s=%e peak_rss_kib=%M" timeout 14400 nice -n 10 $T/kissat/build/kissat --plain --phase=0 -q sorted.cnf sorted.drat; echo "kissat exit=$?"; ls -la sorted.drat
/usr/bin/time -f "drat-trim lrat elapsed_s=%e peak_rss_kib=%M" timeout 20000 nice -n 10 $T/drat-trim/drat-trim sorted.cnf sorted.drat -L sorted.lrat -t 19000 | tr '\015' '\012' | grep -a "^s \|core\|lemmas\|RAT\|resolution"
/usr/bin/time -f "lrat-check elapsed_s=%e" nice -n 10 $T/drat-trim/lrat-check sorted.cnf sorted.lrat | grep -a "VERIFIED\|FAIL" | head -3
sha256sum sorted.drat sorted.lrat
python3 -c "
a=h=neg=0
for l in open('sorted.lrat'):
    p=l.split()
    if len(p)>1 and p[1]!='d':
        a+=1; z=p.index('0',1); hs=p[z+1:-1]; h+=len(hs); neg+=sum(1 for x in hs if x.startswith('-'))
print('LRAT additions',a,'hints',h,'negative hints',neg)"
ls -la sorted.lrat; date -u +%FT%TZ; echo PIPELINE-DONE
