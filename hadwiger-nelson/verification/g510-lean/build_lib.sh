#!/usr/bin/env bash
# build_lib.sh BUILD_DIR MODULE...  -- compile modules one at a time (Windows, Git Bash).
# Requires LEAN (lean 4.36.0 executable) and LEAN_PATH (Mathlib build) in the environment.
set -euo pipefail
B="$1"; shift
cd "$B"
export LEAN_PATH="$(cygpath -w "$B");$LEAN_PATH"
for m in "$@"; do
  while :; do
    free=$(powershell -NoProfile -Command "(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory" | tr -d '\r')
    [ "$free" -ge 2500000 ] && break
    echo "waiting for memory ($free KB free)"; sleep 20
  done
  start=$(date +%s)
  if "$LEAN" -j1 -M2450 -DwarningAsError=${WAE:-true} -R . -o "$m.olean" "$m.lean" > "$m.log" 2>&1; then st=0; else st=$?; fi
  echo "$m exit $st $(( $(date +%s) - start ))s olean-sha256 $( [ $st = 0 ] && sha256sum "$m.olean" | cut -c1-64)"
  cat "$m.log"
  [ $st = 0 ] || exit $st
done
