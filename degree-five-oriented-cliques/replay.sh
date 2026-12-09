#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake update
lake exe cache get Mathlib/Tactic.lean Mathlib/GroupTheory/Perm/Cycle/Factors.lean
lake build
lake env lean Main.lean
lake env lean Lower.lean
