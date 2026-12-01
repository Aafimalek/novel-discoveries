#!/usr/bin/env bash
# build_all.sh BUILD_DIR -- end-to-end Windows (Git Bash) kernel check of the G510 certificate.
#
# BUILD_DIR must already hold the staged replay (replay_g510.py ... --stage-only) and the
# generated data modules (gen_lean_510.py: G510Points, G510EdgesNN, G510Edges, core.cnf).
# Steps, one Lean process at a time, each gated on >= 2.5 GB free physical memory:
#   1. repository modules AlgebraicWitness, ExactEdges, RadicalTower (../../lean)
#   2. ColourCNF, G510Points, edge shards (decide +kernel unit checks), G510Edges
#   3. kernel RUP replay (driver, core, inputs, 52 bands) via replay_g510.py --resume
#   4. G510Final: core_eq, no_four_colouring, plane_chromatic_ge_five + axiom audit
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
B="$(cd "$1" && pwd)"
export LEAN="${LEAN:-/c/Users/aafim/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe}"
export LEAN_PATH="${LEAN_PATH:?set LEAN_PATH to the Mathlib build}"
cp "$HERE"/../../lean/{AlgebraicWitness,ExactEdges,TowerArithmetic,RadicalTower}.lean "$B"/
cp "$HERE"/ColourCNF.lean "$HERE"/G510Formula.lean "$HERE"/G510Final.lean "$B"/
sha256sum "$B"/*.lean "$B"/core.cnf | sed "s#$B/##"
"$HERE/run_build.sh" "$B"
python "$(cygpath -w "$HERE/replay_g510.py")" 510 "$(cygpath -w "$B/core.cnf")" "$(cygpath -w "${TRACE:?set TRACE to g510-4.lrat}")" \
  "$(cygpath -w "$B")" --lean "$(cygpath -w "$LEAN")" --resume --timeout "${BAND_TIMEOUT:-1800}"
"$HERE/build_lib.sh" "$B" G510Formula G510Final
