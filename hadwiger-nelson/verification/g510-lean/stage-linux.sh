#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 6 ]]; then
  printf 'Usage: %s LEAN_BIN VERIFIED_CORE PINNED_LRAT VERTICES EDGES BUILD_DIR\n' "$0" >&2
  exit 2
fi
source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
stage=$(realpath -m "$6")
export PYTHONDONTWRITEBYTECODE=1
python3 "$source_dir/replay_g510.py" 510 "$2" "$3" "$stage" --lean "$1" \
  --hints 45000 --cache-size 1024 --stage-only --offline-linux-stage
python3 "$source_dir/gen_lean_510.py" "$4" "$5" "$stage"
cmp -- "$2" "$stage/core.cnf"
cp -- "$source_dir/../../lean/"{AlgebraicWitness,ExactEdges,TowerArithmetic,RadicalTower}.lean "$stage/"
cp -- "$source_dir/"{ColourCNF,G510Formula,G510Final,G510AuditFirstGeometry,G510AuditGeometry}.lean "$stage/"
cd -- "$stage"
sha256sum AlgebraicWitness.lean ExactEdges.lean TowerArithmetic.lean RadicalTower.lean ColourCNF.lean \
  G510Points.lean G510Edges*.lean G510Audit*.lean G510Formula.lean G510Final.lean > geometry.sha256
sha256sum core.cnf manifest.json geometry.sha256
