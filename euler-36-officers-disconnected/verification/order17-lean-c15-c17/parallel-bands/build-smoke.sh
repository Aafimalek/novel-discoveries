#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 5 ]]; then
  printf 'Usage: %s LEAN_BIN CORE_CNF NEGATIVE_LRAT CORE_OLEAN_DIR BUILD_DIR\n' "$0" >&2
  exit 2
fi
source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
lean=$(realpath "$1")
core=$(realpath "$2")
trace=$(realpath "$3")
core_build=$(realpath "$4")
mkdir -- "$5"
work=$(realpath "$5")

"$lean" --version
cmp -- "$core" "$core_build/core.cnf"
sha256sum "$core" "$trace" "$core_build/FastRupDriver.lean"
python3 "$source_dir/stage_smoke.py" "$core" "$trace" "$work"
cp -- "$source_dir/ParallelBandBridge.lean" "$work"
export LEAN_PATH="$work:$core_build:${LEAN_PATH:-}"
cd -- "$work"

run() {
  timeout 80 nice -n 14 "$lean" -j1 -M1800 -DwarningAsError=true \
    -R "$work" -o "$work/$1.olean" "$work/$1.lean" > "$1.log" 2>&1
}

run ParallelBandBridge
run SmokeBand1 &
first=$!
run SmokeBand2 &
second=$!
status=0
wait "$first" || status=$?
wait "$second" || status=$?
cat SmokeBand1.log SmokeBand2.log
test "$status" -eq 0
run SmokeCompose || status=$?
cat SmokeCompose.log
test "$status" -eq 0
grep -Fxq "'Euler.ParallelSmoke.through14042' depends on axioms: [propext, Classical.choice, Quot.sound]" SmokeCompose.log
sha256sum ParallelBandBridge.lean Smoke*.lean Smoke*.cnf Smoke*.lrat
