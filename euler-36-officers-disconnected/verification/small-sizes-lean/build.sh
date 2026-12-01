#!/usr/bin/env bash
# Build Lean modules of the size-14/15/16 package, one process at a time.
#
# Usage: bash build.sh OUT_DIR MODULE[=SOURCE] ...
#   MODULE           a module of this directory (source MODULE.lean here)
#   MODULE=SOURCE    a module compiled from an explicit source file
#   LatinGap         is taken from orthogonal-latin-square-gap/lean
#
# Memory policy (shared machine): one Lean process, -M2450, and wait until
# Windows reports at least 2,500,000 KB free before each compilation.
set -euo pipefail
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
OUT=${1:?OUT_DIR required}
shift
mkdir -p "$OUT"
OUTW=$(cd "$OUT" && pwd -W)
PKG=${MATHLIB_PACKAGES:-C:/Users/aafim/Downloads/Novel-discoveries/novel-discoveries/orthogonal-latin-square-gap/lean/.lake/packages}
LP="$OUTW"
for p in mathlib batteries aesop Qq proofwidgets importGraph LeanSearchClient plausible Cli; do
  LP="$LP;$PKG/$p/.lake/build/lib/lean"
done
export LEAN_PATH="$LP"
TIMEOUT=${LEAN_TIMEOUT:-7200}

wait_for_memory() {
  while true; do
    local free
    free=$(powershell.exe -NoProfile -Command "(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory" | tr -d '\r ')
    if [ "${free:-0}" -ge 2500000 ]; then
      echo "free-memory-kb $free"
      return
    fi
    echo "free-memory-kb $free < 2500000; waiting 60 s" >&2
    sleep 60
  done
}

lean --version
for spec in "$@"; do
  m=${spec%%=*}
  if [ "$spec" != "$m" ]; then src=${spec#*=}
  elif [ "$m" = LatinGap ]; then src="$ROOT/orthogonal-latin-square-gap/lean/LatinGap.lean"
  else src="$HERE/$m.lean"; fi
  wait_for_memory
  echo "== $m  $(sha256sum "$src" | cut -d' ' -f1)  ${src#$ROOT/}"
  start=$(date +%s)
  srcdir=$(cd "$(dirname "$src")" && pwd -W)
  (cd "$srcdir" && timeout "$TIMEOUT" lean -M2450 -DwarningAsError=true --root="$srcdir" \
     -o "$OUTW/$m.olean" -i "$OUTW/$m.ilean" "$srcdir/$(basename "$src")")
  echo "== $m ok ($(( $(date +%s) - start )) s)"
done
