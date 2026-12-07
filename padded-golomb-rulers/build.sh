#!/usr/bin/env bash
# Single-entry Lean build of the padded Golomb ruler development.
#
#   ./build.sh               build everything, including the finite base b=61..496
#   JOBS=3 ./build.sh        run three finite-base kernel checks at once
#   BUILD=/path ./build.sh   keep (and reuse) the .olean files in a chosen directory
#
# The cases b=61..496 are generated deterministically from certificates.csv by
# generate_packed_cases.py; the integers they contain are hints that Lean
# recomputes. Each case takes up to ~2.6 GB and up to a few minutes.
set -euo pipefail
cd "$(dirname "$0")"
BUILD="${BUILD:-$(mktemp -d)}"
JOBS="${JOBS:-2}"
PY="${PYTHON:-python3}"
export PYTHONIOENCODING=utf-8
mkdir -p "$BUILD"
if command -v cygpath >/dev/null 2>&1; then ROOT="$(cygpath -w "$BUILD")"; else ROOT="$BUILD"; fi
export LEAN_PATH="$ROOT" ROOT BUILD

module() {  # compile a source file in this directory into an importable module
  echo "lean $1"
  lean -M 3000 -o "$BUILD/$1.olean" "$1.lean"
}

for m in Foundations Deletion FiniteCore SparseCore SparseHistogram PackedHistogram \
         PackedRanges FiniteSmall FiniteSparse PackedBatch Schedule Spacing Short Uniform Sets Middle; do
  module "$m"
done

"$PY" generate_packed_cases.py 41 60 | tr -d '\r' | cmp PackedBatch.lean -
for b in $(seq 61 496); do
  "$PY" generate_packed_cases.py "$b" "$b" --block-size 32 > "$BUILD/Case$b.lean"
done
seq 61 496 | xargs -P "$JOBS" -I{} sh -c '
  test -f "$BUILD/Case{}.olean" && exit 0
  lean --root="$ROOT" -M 2600 -o "$BUILD/Case{}.olean" "$BUILD/Case{}.lean" \
    > "$BUILD/Case{}.log" 2>&1 || { cat "$BUILD/Case{}.log"; exit 255; }
  echo "kernel-checked b={}"'

"$PY" generate_finite_base.py > "$BUILD/FiniteBase.lean"
lean --root="$ROOT" -M 6000 -o "$BUILD/FiniteBase.olean" "$BUILD/FiniteBase.lean"
lean -M 3000 Problem4.lean | tee "$BUILD/Problem4.out"

# Independent modules kept for the paper's other claims.
for m in Transfer Cut Rows; do lean "$m.lean"; done
lean -M 1800 Ruler.lean
lean -M 2200 "$PWD/Bands.lean"

# Hygiene: no sorry, no new axioms, no native code, in sources or generated files.
if grep -nE '\bsorry\b|^\s*axiom\b|native_decide|implemented_by|@\[extern' \
     ./*.lean "$BUILD"/Case*.lean "$BUILD/FiniteBase.lean"; then
  echo "forbidden construct found" >&2; exit 1
fi
grep -q "'Golomb.problem4' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
  "$BUILD/Problem4.out"
for t in problem4_upTo496 problem4_sets problem4_sets_upTo496; do
  grep -q "'Golomb.$t' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
    "$BUILD/Problem4.out"
done
echo "BUILD OK"
