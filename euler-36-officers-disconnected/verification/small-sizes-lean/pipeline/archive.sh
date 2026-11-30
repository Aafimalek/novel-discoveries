#!/usr/bin/env bash
# archive.sh NAME : copy a finished case into the repo (cases/NAME)
NAME=$1
H=/mnt/c/Users/aafim/Downloads/Novel-discoveries/nd-worktrees/euler-small/euler-36-officers-disconnected/verification/small-sizes-lean
W=/var/tmp/claude-small
S=$W/stage/$NAME; C=$H/cases/$NAME; mkdir -p $C
gzip -9nc $S/core.cnf > $C/core.cnf.gz
L=$(python3 -c "import json;print(json.load(open('$S/manifest.json'))['lrat_sha256'])")
for f in $W/$NAME/*.core.lrat; do [ "$(sha256sum $f | cut -d' ' -f1)" = "$L" ] && gzip -9nc $f > $C/core.lrat.gz && echo "lrat $f"; done
cp $W/$NAME/*.solve.log $W/$NAME/*.lratcheck.log $W/$NAME/*.shrink.log $C/ 2>/dev/null
cp $W/c16/$NAME.cube $C/cube.txt 2>/dev/null
cp $S/manifest.json $S/${NAME^^}CoreOk.lean $S/${NAME^^}Linked.lean $C/
cp $W/logs/$NAME-kernel-build.log $C/$NAME.wsl-kernel-build.log
grep -E "valid. depends|no_design. depends|error" $C/$NAME.wsl-kernel-build.log
ls $C
