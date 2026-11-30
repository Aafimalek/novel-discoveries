#!/bin/bash
# cad.sh NAME [INPUT.cnf] -- pure-RUP LRAT for one corrected formula via CaDiCaL 2.1.3 --lrat,
# trimmed by lrat-trim, renumbered to the used input rows (renumber-lrat.py), checked by lrat-check.
# NAME.cnf is read from /var/tmp/claude-case3/cnf unless INPUT.cnf is given (e.g. a drat-trim core).
# Output: /var/tmp/claude-case3/cad/NAME/{core.cnf,core.lrat,pipeline.log}
set -u
T=/var/tmp/claude-tools; N=$1; O=/var/tmp/claude-case3/cad/$N; mkdir -p $O; cd $O
IN=${2:-/var/tmp/claude-case3/cnf/$N.cnf}
exec > $O/pipeline.log 2>&1
date -u +%FT%TZ; cp $IN orig.cnf; sha256sum orig.cnf; head -1 orig.cnf
$T/cadical/build/cadical --version; echo "cadical options: ${CAD_OPTS:-} -q --lrat --no-binary"
/usr/bin/time -f "cadical elapsed_s=%e peak_rss_kib=%M" timeout 28000 nice -n 10 \
  $T/cadical/build/cadical ${CAD_OPTS:-} -q --lrat --no-binary orig.cnf full.lrat; echo "cadical exit=$?"
ls -la full.lrat
/usr/bin/time -f "lrat-trim elapsed_s=%e peak_rss_kib=%M" nice -n 10 \
  $T/lrat-trim/lrat-trim --ascii --rup orig.cnf full.lrat trim.lrat; echo "lrat-trim exit=$?"
rm -f full.lrat
python3 /var/tmp/claude-case3/renumber-lrat.py orig.cnf trim.lrat core.cnf core.lrat; rm -f trim.lrat; head -1 core.cnf
/usr/bin/time -f "lrat-check elapsed_s=%e" nice -n 10 $T/drat-trim/lrat-check core.cnf core.lrat | grep -a "VERIFIED\|FAIL" | head -3
python3 - <<'PY'
# subset check: every core row is a row of the input formula (as a literal set)
def rows(p):
    return [frozenset(map(int, l.split()[:-1])) for l in open(p) if l.strip() and l[0] not in 'cp']
orig = set(rows('orig.cnf')); core = rows('core.cnf')
print('core rows', len(core), 'all in input:', all(r in orig for r in core))
a = h = neg = 0
for l in open('core.lrat'):
    p = l.split()
    if len(p) > 1 and p[1] != 'd':
        a += 1; z = p.index('0', 1); hs = p[z + 1:-1]; h += len(hs); neg += sum(1 for x in hs if x.startswith('-'))
print('LRAT additions', a, 'hints', h, 'negative hints', neg)
PY
sha256sum orig.cnf core.cnf core.lrat; ls -la core.lrat; date -u +%FT%TZ; echo PIPELINE-DONE
