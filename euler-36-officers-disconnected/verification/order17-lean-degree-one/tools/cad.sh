#!/bin/bash
# cad.sh NAME LIMIT : CaDiCaL --lrat on NAME.cnf (cwd) -> NAME.lrat; log NAME.out
n=$1; L=${2:-3600}
nice -n 10 /usr/bin/time -f "%e s %M KB" timeout $L /var/tmp/claude-tools/cadical/build/cadical -q --lrat --no-binary $n.cnf $n.lrat > $n.out 2>&1
echo "rc=$?" >> $n.out
