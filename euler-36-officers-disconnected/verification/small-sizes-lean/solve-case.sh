#!/usr/bin/env bash
# Generate, solve, trim, renumber and independently check one formula (run in WSL).
#
# usage: solve-case.sh NAME SIZE M [gen.py options ...]
# Writes /var/tmp/claude-small/NAME/{NAME.cnf, NAME.drat, NAME.raw.lrat,
# NAME.core.cnf, NAME.core.lrat, NAME.solve.log}.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
NAME=$1; SIZE=$2; M=$3; shift 3
W=/var/tmp/claude-small/$NAME
KISSAT=/var/tmp/claude-tools/kissat/build/kissat
DT=/var/tmp/claude-tools/drat-trim
mkdir -p "$W"
cd "$W"
exec > >(tee "$NAME.solve.log") 2>&1
echo "case $NAME size $SIZE minimum $M options: $*"
echo "date $(date -u +%FT%TZ)"
echo "kissat $($KISSAT --version)"
echo "gen.py $(sha256sum "$HERE/gen.py" | cut -d' ' -f1)"
echo "renumber.py $(sha256sum "$HERE/renumber.py" | cut -d' ' -f1)"
echo "drat-trim $(sha256sum $DT/drat-trim | cut -d' ' -f1) lrat-check $(sha256sum $DT/lrat-check | cut -d' ' -f1)"
python3 "$HERE/gen.py" "$SIZE" "$M" "$NAME.cnf" "$@"
ulimit -v 2500000
set +e
start=$(date +%s)
nice -n 10 "$KISSAT" --plain -q "$NAME.cnf" --no-binary "$NAME.drat"
rc=$?
set -e
echo "kissat exit $rc ($(( $(date +%s) - start )) s)"
[ "$rc" = 20 ] || exit 1
start=$(date +%s)
nice -n 10 "$DT/drat-trim" "$NAME.cnf" "$NAME.drat" -L "$NAME.raw.lrat" | grep -E "^s |core|RAT"
echo "drat-trim ($(( $(date +%s) - start )) s)"
python3 "$HERE/renumber.py" "$NAME.cnf" "$NAME.raw.lrat" "$NAME.core.cnf" "$NAME.core.lrat"
"$DT/lrat-check" "$NAME.core.cnf" "$NAME.core.lrat" > "$NAME.lratcheck.log" 2>&1 || true
cat "$NAME.lratcheck.log"
grep -qx "c VERIFIED" "$NAME.lratcheck.log"
echo "lrat-check core: VERIFIED"
sha256sum "$NAME.cnf" "$NAME.core.cnf" "$NAME.core.lrat"
rm -f "$NAME.drat" "$NAME.raw.lrat"
