#!/usr/bin/env bash
# Build Lean modules with the read-only WSL Lean 4.36.0 toolchain, one process at a time.
#
# Usage (inside WSL): bash build-wsl.sh OUT_DIR MODULE[=SOURCE] ...
#   MODULE           a module of this directory (source MODULE.lean here)
#   MODULE=SOURCE    a module compiled from an explicit source file
#   LatinGap         is taken from orthogonal-latin-square-gap/lean
# Each module: lean -M${LEAN_MEM:-2450} -DwarningAsError=true; source SHA-256 printed first.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
OUT=${1:?OUT_DIR required}
shift
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd)
TC=/var/tmp/codex-euler-lean-v436
LEAN=$TC/verified/lean-4.36.0-linux/bin/lean
# LEAN_EXTRA_PATH (colon separated) is searched after OUT_DIR and before Mathlib, e.g. the
# flattened size-17 base /var/tmp/claude-c17/c14 and the shared kernel-band objects.
export LEAN_PATH="$OUT:${LEAN_EXTRA_PATH:+$LEAN_EXTRA_PATH:}$(cat $TC/native-lean-path)"
TIMEOUT=${LEAN_TIMEOUT:-7200}
"$LEAN" --version
for spec in "$@"; do
  m=${spec%%=*}
  if [ "$spec" != "$m" ]; then src=${spec#*=}
  elif [ "$m" = LatinGap ]; then src="$ROOT/orthogonal-latin-square-gap/lean/LatinGap.lean"
  else src="$HERE/$m.lean"; fi
  [ -s "$src" ] || { echo "empty or missing source $src"; exit 1; }
  echo "== $m  $(sha256sum "$src" | cut -d' ' -f1)  ${src#$ROOT/}"
  start=$(date +%s)
  srcdir=$(cd "$(dirname "$src")" && pwd)
  (cd "$srcdir" && /usr/bin/time -f "== $m peak_rss_kib=%M" timeout "$TIMEOUT" nice -n 5 "$LEAN" -M"${LEAN_MEM:-2450}" \
     -DwarningAsError=true --root="$srcdir" -o "$OUT/$m.olean" -i "$OUT/$m.ilean" "$srcdir/$(basename "$src")")
  echo "== $m ok ($(( $(date +%s) - start )) s)"
done
