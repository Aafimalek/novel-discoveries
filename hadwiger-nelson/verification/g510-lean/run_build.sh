#!/usr/bin/env bash
# run_build.sh BUILD_LIB_DIR -- full G510 build on Windows (Git Bash): libraries, data, kernel bands, final theorem.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
B="$1"
export LEAN="${LEAN:-/c/Users/aafim/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe}"
export LEAN_PATH="${LEAN_PATH:?set LEAN_PATH to the Mathlib fc4f59e5 build (lake env printenv LEAN_PATH)}"
# the pre-existing repository modules trip newer linters; their warnings are not errors here
WAE=false "$HERE/build_lib.sh" "$B" ${PRE:-TowerArithmetic AlgebraicWitness ExactEdges RadicalTower}
"$HERE/build_lib.sh" "$B" ColourCNF G510Points $(cd "$B" && ls G510Edges[0-9][0-9].lean | sed 's/.lean//') G510Edges
