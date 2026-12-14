#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake exe cache get Mathlib.Tactic Mathlib.GroupTheory.Perm.Cycle.Factors
lake build
lake env lean Main.lean
lake env lean Lower.lean
lake env lean Order17Budget.lean
lake env lean Order17Sources.lean
lake env lean Order17Discrepancy.lean
lake env lean Order17Encoding.lean
lake env lean Order17Pins.lean
lake env lean Order17Sort.lean
lake env lean Order17CaseConditions.lean
lake env lean Order17Census.lean
lake env lean Order17Exhaustive.lean
lake env lean order17/profile/RawProgram.lean
lake env lean order17/profile/UnitPreprocess.lean
lake env lean order17/leanpass/FinalCore50.lean
lake env lean order17/leanpass/FinalCore55.lean
