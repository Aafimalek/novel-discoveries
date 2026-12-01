#!/usr/bin/env bash
# Build staged case chains one after another with the WSL toolchain (run in WSL).
# usage: run-chains.sh NAME ...   (stages in /var/tmp/claude-small/stage/NAME)
# With SKIP_DRIVER=1 the shared FastRupDriver object is not rebuilt.
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
W=/var/tmp/claude-small
for n in "$@"; do
  BUILD_SCRIPT=build-wsl.sh bash "$HERE/build-case.sh" $W/olean $W/stage/$n ${SKIP_DRIVER:+${n^^}ProofCore} > $W/logs/$n-kernel-build.log 2>&1
  echo "$n exit $?" >> $W/logs/chains.log
done
