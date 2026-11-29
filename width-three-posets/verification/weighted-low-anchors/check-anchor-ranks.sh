#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 ]]; then
  echo "usage: LEAN_BIN=... LEAN_PATH=... bash check-anchor-ranks.sh CHECKED_POSET_DIR NEW_DIR" >&2
  exit 2
fi

here=$(cd "$(dirname "$0")" && pwd)
prior=$(cd "$1" && pwd)
lean_bin=${LEAN_BIN:-lean}
lean_path=${LEAN_PATH:?provide the compiled Mathlib and its dependency paths}
version=$("$lean_bin" --version)
[[ $version == *"commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,"* ]]
printf '%s\n' "$version"
test -f "$prior/WeightedBranchGap.olean"
printf '%s  %s\n' 43e0ce1706fd1b298fcfea9e8c5a093a2403a5c2d036a7a993d58529aa24e7d4 "$prior/WeightedBranchGap.lean" |
  sha256sum --check --status
mkdir -- "$2"
build=$(cd "$2" && pwd)
source_file="$build/WeightedAnchorRanks.lean"
sed 's/\r$//' "$here/WeightedAnchorRanks.lean" > "$source_file"
printf '%s  %s\n' f9a2d644d7181b85ffd42e24bac8b10ab99e1e2b305eed2a79e9420bbf0d1662 "$source_file" |
  sha256sum --check --status
export LEAN_PATH="$build:$prior:$prior/prereqs:$lean_path"
cd "$build"
"$lean_bin" -j1 -M2500 -DwarningAsError=true -o WeightedAnchorRanks.olean WeightedAnchorRanks.lean | tee axioms.log
expected="'WidthThree.WeightedLowAnchors.weightedAnchorRanks_of_downsets' depends on axioms: [propext, Classical.choice, Quot.sound]"
grep -F "$expected" <<<"$(tr -s '[:space:]' ' ' < axioms.log)" >/dev/null
echo "Targeted build exit 0. Anchor-rank theorem axiom audit passed."
