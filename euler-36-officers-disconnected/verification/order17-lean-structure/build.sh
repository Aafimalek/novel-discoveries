#!/usr/bin/env bash
# Fresh-directory build of the order-17 structural modules.
#
# Usage: bash build.sh OUT_DIR [MODULE ...]
#   OUT_DIR  a new (empty) directory that receives the .olean/.ilean files
#   MODULE   optional subset of the module list below (default: all, in order)
#
# Environment:
#   MATHLIB_PACKAGES  the `.lake/packages` directory of a Lake project pinned to
#                     Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with built
#                     oleans (default: the main checkout's LatinGap project).
#
# Memory policy (shared machine): one Lean process at a time, -M2450, and wait
# until Windows reports at least 2,500,000 KB free before each compilation.
set -euo pipefail
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0

HERE=$(cd "$(dirname "$0")" && pwd)
VER=$(cd "$HERE/.." && pwd)
ROOT=$(cd "$VER/../.." && pwd)
OUT=${1:?OUT_DIR required}
shift || true
mkdir -p "$OUT"
OUTW=$(cd "$OUT" && pwd -W)
PKG=${MATHLIB_PACKAGES:-C:/Users/aafim/Downloads/Novel-discoveries/novel-discoveries/orthogonal-latin-square-gap/lean/.lake/packages}

LP="$OUTW"
for p in mathlib batteries aesop Qq proofwidgets importGraph LeanSearchClient plausible Cli; do
  LP="$LP;$PKG/$p/.lake/build/lib/lean"
done
export LEAN_PATH="$LP"

# module name -> source file (dependency order)
declare -a ORDER=(LatinGap EulerAllUsed EulerAllUsedProfile EulerAllUsedFrequencies
  EulerDegreeZeroCauchy EulerSeventeenDegrees EulerMinTwoCaseSplit EulerSeventeenStructure
  EulerPairEncoding EulerStructurePairKey)
declare -A SRC=(
  [LatinGap]="$ROOT/orthogonal-latin-square-gap/lean/LatinGap.lean"
  [EulerAllUsed]="$VER/order17-lean-all-used/EulerAllUsed.lean"
  [EulerAllUsedProfile]="$VER/order17-lean-all-used/EulerAllUsedProfile.lean"
  [EulerAllUsedFrequencies]="$VER/order17-lean-all-used/EulerAllUsedFrequencies.lean"
  [EulerDegreeZeroCauchy]="$HERE/EulerDegreeZeroCauchy.lean"
  [EulerSeventeenDegrees]="$HERE/EulerSeventeenDegrees.lean"
  [EulerMinTwoCaseSplit]="$HERE/EulerMinTwoCaseSplit.lean"
  [EulerSeventeenStructure]="$HERE/EulerSeventeenStructure.lean"
  [EulerPairEncoding]="$ROOT/orthogonal-latin-square-gap/lean/EulerPairEncoding.lean"
  [EulerStructurePairKey]="$HERE/EulerStructurePairKey.lean"
)

if [ $# -gt 0 ]; then MODS=("$@"); else MODS=("${ORDER[@]}"); fi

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
echo "LEAN_PATH=$LEAN_PATH"
for m in "${MODS[@]}"; do
  src=${SRC[$m]}
  wait_for_memory
  echo "== $m  $(sha256sum "$src" | cut -d' ' -f1)  ${src#$ROOT/}"
  start=$(date +%s)
  srcdir=$(cd "$(dirname "$src")" && pwd -W)
  (cd "$srcdir" && lean -M2450 -DwarningAsError=true --root="$srcdir" -o "$OUTW/$m.olean" -i "$OUTW/$m.ilean" "$(basename "$src")")
  echo "== $m ok ($(( $(date +%s) - start )) s)"
done
