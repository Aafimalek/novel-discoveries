#!/bin/bash
# case-3 kernel chains, one formula at a time (each uses both Lean slots)
cd /var/tmp/claude-strengthen
while pgrep -f "[r]unx.sh low-double-cross1.2" >/dev/null; do sleep 30; done
C=/var/tmp/claude-case3/cnf
for spec in low-double-same.2:XLoSame2 low-double-cross2.2:XLoCross22 low-double-same.0:XLoSame0 low-double-cross2.0:XLoCross20 high-double-same:XHiSame low-double-cross1.0:XLoCross10 high-double-cross1:XHiCross1 high-double-cross2:XHiCross2; do
  n=${spec%%:*}; t=${spec##*:}
  bash runx2.sh $n $t $n.X $C/$n.noanchor.cnf > x-$t.log 2>&1
  tail -1 x-$t.log
done
