#!/usr/bin/env bash
# Solve, trim, renumber and independently check a prepared formula (run in WSL).
#
# usage: solve-cnf.sh NAME INPUT.cnf [SOLVER]   SOLVER: kissat (default) or cadical
# Writes /var/tmp/claude-small/NAME/{NAME.cnf, NAME.core.cnf, NAME.core.lrat, NAME.solve.log}.
# kissat --plain DRAT is trimmed by drat-trim; cadical --lrat is trimmed the same way.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
NAME=$1; IN=$2; SOLVER=${3:-kissat}
W=/var/tmp/claude-small/$NAME
KISSAT=/var/tmp/claude-tools/kissat/build/kissat
CADICAL=/var/tmp/claude-tools/cadical/build/cadical
DT=/var/tmp/claude-tools/drat-trim
mkdir -p "$W"
cp "$IN" "$W/$NAME.cnf"
cd "$W"
exec > >(tee "$NAME.solve.log") 2>&1
echo "case $NAME input $(sha256sum "$NAME.cnf" | cut -d' ' -f1) solver $SOLVER"
echo "date $(date -u +%FT%TZ)"
echo "renumber.py $(sha256sum "$HERE/renumber.py" | cut -d' ' -f1)"
echo "drat-trim $(sha256sum $DT/drat-trim | cut -d' ' -f1) lrat-check $(sha256sum $DT/lrat-check | cut -d' ' -f1)"
ulimit -v 4000000
set +e
start=$(date +%s)
if [ "$SOLVER" = cadical ]; then
  echo "cadical $($CADICAL --version)"
  nice -n 10 "$CADICAL" -q --no-binary "$NAME.cnf" "$NAME.drat"
else
  echo "kissat $($KISSAT --version)"
  nice -n 10 "$KISSAT" --plain -q "$NAME.cnf" --no-binary "$NAME.drat"
fi
rc=$?
set -e
echo "solver exit $rc ($(( $(date +%s) - start )) s)"
[ "$rc" = 20 ] || exit 1
start=$(date +%s)
nice -n 10 "$DT/drat-trim" "$NAME.cnf" "$NAME.drat" -L "$NAME.raw.lrat" | grep -E "^s |core|RAT"
echo "drat-trim ($(( $(date +%s) - start )) s)"
python3 "$HERE/renumber.py" "$NAME.cnf" "$NAME.raw.lrat" "$NAME.core.cnf" "$NAME.core.lrat"
"$DT/lrat-check" "$NAME.core.cnf" "$NAME.core.lrat" > "$NAME.lratcheck.log" 2>&1 || true
cat "$NAME.lratcheck.log"
grep -qx "c VERIFIED" "$NAME.lratcheck.log"
echo "lrat-check core: VERIFIED"
awk '$2!="d"{z=0;for(i=2;i<=NF;i++)if($i=="0"){z=i;break}; h+=NF-1-z; a++} END{print "additions",a,"hints",h}' "$NAME.core.lrat"
sha256sum "$NAME.cnf" "$NAME.core.cnf" "$NAME.core.lrat"
rm -f "$NAME.drat" "$NAME.raw.lrat"
