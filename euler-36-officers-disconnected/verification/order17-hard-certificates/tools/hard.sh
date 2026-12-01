#!/bin/bash
# hard.sh NAME -- check one hard formula with cake_lpr.
# The formula is dimacs/NAME.cnf, written by DumpHardCNF.lean from the Lean clause list.
# The core proof (CORE.cnf, CORE.lrat) is remapped onto it by coremap.py + remap-lrat
# (both untrusted); zero.lrat is already a proof of the full formula and is used as is.
set -u
NAME=$1; H=/var/tmp/claude-hard; T=$H/tools; CAKE=/var/tmp/claude-tools/cake_lpr
C3=/var/tmp/claude-case3/cad
case $NAME in
  high-*|low-*) CORE=$C3/$NAME.noanchor/core.cnf; LRAT=$C3/$NAME.noanchor/core.lrat ;;
  one) CORE=/var/tmp/claude-one/sorted.cnf; LRAT=/var/tmp/claude-one/sorted.cadical.lrat ;;
  zero) CORE=; LRAT=/var/tmp/claude-zero-cad/zero.lrat ;;
  *) echo "unknown $NAME"; exit 2 ;;
esac
CNF=$H/dimacs/$NAME.cnf; P=$H/proofs; mkdir -p $P $H/logs
exec > $H/logs/$NAME.log 2>&1
echo "=== $NAME $(date -u +%FT%TZ)"
sha256sum $CAKE/cake_lpr $CAKE/cake_lpr.S $CNF
if [ -n "$CORE" ]; then
  sha256sum $CORE $LRAT
  K=$(awk '/^p cnf/{print $4; exit}' $CORE); N=$(awk '/^p cnf/{print $4; exit}' $CNF)
  python3 -I $T/coremap.py $CNF $CORE $P/$NAME.map || exit 3
  /usr/bin/time -f "remap elapsed_s=%e" nice -n 10 $T/remap-lrat $K $N $P/$NAME.map < $LRAT > $P/$NAME.lrat || exit 4
  PROOF=$P/$NAME.lrat
else
  PROOF=$LRAT
fi
sha256sum $PROOF; stat -c "proof_bytes=%s" $PROOF
/usr/bin/time -f "cake_lpr elapsed_s=%e peak_rss_kib=%M" nice -n 10 $CAKE/cake_lpr \
  --CML_HEAP_SIZE=5000 --CML_STACK_SIZE=2000 $CNF $PROOF > $H/logs/$NAME.cake.out
echo "cake_lpr exit=$?"
cat $H/logs/$NAME.cake.out
# cake_lpr exits 0 also when the proof is rejected: the verdict is the output line.
if [ "$(cat $H/logs/$NAME.cake.out)" = "s VERIFIED UNSAT" ]; then echo "RESULT $NAME VERIFIED"; else echo "RESULT $NAME FAILED"; fi
echo "=== done $(date -u +%FT%TZ)"
