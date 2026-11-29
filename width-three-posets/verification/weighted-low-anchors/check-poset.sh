#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 ]]; then
  echo "usage: LEAN_BIN=... LEAN_PATH=... bash check-poset.sh NEW_DIR MATHLIB_CHECKOUT" >&2
  exit 2
fi

here=$(cd "$(dirname "$0")" && pwd)
prior="$here/../joint-rank-pooling/lean-comparison-frequencies"
lean_bin=${LEAN_BIN:-lean}
lean_path=${LEAN_PATH:?provide the compiled Mathlib and its dependency paths}
mathlib=$(cd "$2" && pwd)
test "$(git -c "safe.directory=$mathlib" -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
version=$("$lean_bin" --version)
[[ $version == *"commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,"* ]]
printf '%s\n' "$version"
echo "Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
mkdir -- "$1"
build=$(cd "$1" && pwd)
archive="$prior/width-joint-exact-replay.tar.gz"
printf '%s  %s\n' 386313742f81e2d0118a25666f19bc419d9499129cec3b4d0a3fcac74398a53e "$archive" |
  sha256sum --check --status
tar -xzf "$archive" -C "$build"

stage() {
  local name
  name=$(basename "$1")
  sed 's/\r$//' "$1" > "$build/$name"
  printf '%s  %s\n' "$2" "$build/$name" | sha256sum --check --status
}
stage "$prior/JointBranchOrderDraft.lean" 0a1300ece85a5fe92737f813eb5e73718ca5f14c2e3c582a15dec0566a0c6b23
stage "$here/WeightedClipping.lean" 9ce5b967ab0d6e68ce3311fab1765311b3c828ab65c61069bb8c233a925a7dbd
stage "$here/WeightedAntitone.lean" 7ec0e2047e17e8ac3396aec234282fbda1bf84018cf3d13053504d08d651f29e
stage "$here/WeightedGap.lean" 19e4885541d739c91ea667925f11a9a339b85e93d8ee3c919bf99b8036f286ae
stage "$here/WeightedBranchGap.lean" 43e0ce1706fd1b298fcfea9e8c5a093a2403a5c2d036a7a993d58529aa24e7d4
export LEAN_PATH="$build:$build/prereqs:$lean_path"
cd "$build"
build_module() {
  "$lean_bin" -j1 -M2500 -DwarningAsError=true -o "$1.olean" "$1.lean"
}
(
  cd prereqs
  for module in BranchSwap BranchOrder MultiRankStep JointCapDraft AntitonePrefixDraft; do
    "$lean_bin" -j1 -M2500 -o "$module.olean" "$module.lean"
  done
)
for module in ConditionalBinListDraft JointBranchOrderDraft; do
  "$lean_bin" -j1 -M2500 -o "$module.olean" "$module.lean"
done
for module in WeightedClipping WeightedAntitone WeightedGap; do
  build_module "$module"
done
build_module WeightedBranchGap | tee weighted-branch-axioms.log
flattened=$(tr -s '[:space:]' ' ' < weighted-branch-axioms.log)
for theorem in weightedComparisonCount_of_anchor_budget weightedRankingGap_impossible; do
  expected="'WidthThree.WeightedLowAnchors.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]"
  grep -F "$expected" <<<"$flattened" >/dev/null
done
echo "Clean build exit 0. Both finite-poset theorem audits passed."
