# Handoff (2026-11-30 evening): Claude works on Euler only

Scope from the user: **Claude works only on Euler's 36 officers** (finish the full Lean proof
that the minimum is 18). **Codex** works on Hadwiger–Nelson (G510 Lean check), Frankl
(height six) and nine separated subset sums. Erdős–Szekeres 33, Singer circuit and width three
are **dropped**; their work is saved on their branches.

## Goal

One Lean theorem: every linear saturated `Design 6` has card ≥ 18, plus
`EulerOfficers.exists_maximal_eighteen`. The live checklist is
`euler-36-officers-disconnected/verification/MINIMUM-18-LEAN-COVERAGE.md`.

## Done (kernel-checked, standard axioms only)

- Witness 18; `LatinGap.six_lower_bound` (card ≥ 14).
- Size 17: degree zero excluded and degree facts; five-way case split `minTwo_case_split`
  (`order17-lean-structure`, merged).
- Case 1 (all low pairs used, C01–C17): `AllUsedComplete.allUsed_seventeen_impossible`, one
  environment (`order17-lean-allused-unified/README.md`).
- Case 2 (two neighbours): `Families.Q2Linked.no_design_two_neighbors_one_group`, joined:
  `Structure17.minTwo_cases_after_q2`, so only cases 3, 4, 5 remain.

## In progress

| Piece | Where | State |
|---|---|---|
| Case 3, two groups (9 formulas) | agent, branch `research/claude-euler-families-20261130` | Corrected formulas (anchor rows dropped) all UNSAT, verified twice; Lean geometry link + replay + join being built |
| Case 4, single overlap | Claude, WSL `/var/tmp/claude-one/` (`pipeline.log`) | 22,739-clause core solved UNSAT with `kissat --plain --phase=0` (77 min, DRAT 1.4 GB); drat-trim → `sorted.lrat` running; then lrat-check. Proof is LARGE: plan a parallel banded replay (adapt `order17-lean-c15-c17/parallel-bands/stage-profile.py`) rather than serial `replay-family.py` |
| Case 5, zero overlap | Claude, WSL `/var/tmp/claude-zero/` (`pipeline.log`) | `kissat --plain` on full CNF running; then drat-trim `-c` core → sorted core → re-solve → LRAT |
| Degree-one family (27 formulas) | agent, branch `research/claude-euler-degree-one-20261130` | started |
| Sizes 14, 15, 16 | agent, branch `research/claude-euler-small-20261130` | `Small.exists_normal`, `no_design_of_refutation` K; WIP checkpoints d293514 (unverified) |

Geometry links for cases 4 and 5 (`one_geometry_model`, `zero_geometry_model`) are already K on the
families branch. Only their refutations and the joins are missing.

## Paper

Corrected paper on branch `research/claude-euler-paper-20261130` (commit 81a49b5). It fixes
ten size-17 formulas whose four anchor-order rows were unjustified (audit:
`verification/order17-exact/anchor-order-check/`). Plan: **Zenodo v2 soon** (correction);
**arXiv after the full Lean proof** (math.CO, needs an endorser). Nothing on `main` or Zenodo
has been changed. LaTeX is installed: MiKTeX 25.12 (`pdflatex`) + Tectonic on the user PATH.

## How to build compositions (gotchas)

- Everything joins on the flattened `C14GeometryDeps00–06` base. Project modules
  (`LatinGap`, `EulerAllUsed*`, `EulerAllUsedFullGeometry`, `EulerAllUsedConditionalRefutations`,
  `ArchiveCoreBlocks`) are **shims** `import C14GeometryDeps06`. Objects are deterministic and
  byte-identical across Windows and Linux; reuse only after checking receipts.
- WSL Lean: `/var/tmp/codex-euler-lean-v436/verified/lean-4.36.0-linux/bin/lean`, Mathlib path
  in `/var/tmp/codex-euler-lean-v436/native-lean-path`. Compositions need `-M11000`. WSL has
  12 GB + 16 GB swap (`~/.wslconfig`). Build state lives in `/var/tmp/claude-c17/` (compose,
  unified2, structure, q2, c14, c15/16-kernel, geometry*); the LEAN_PATH is in
  `order17-lean-allused-unified/README.md` and the scratch scripts.
- Run long WSL jobs with `setsid nohup`; background shells die at 2 h.
- **Always hash the source you built.** A truncated empty file once "compiled" successfully.
- Archived formulas can contain rows the written normalization does not justify. Every
  geometry→CNF link must prove every row.
- Kernel LRAT replay needs pure RUP: solve with `kissat --plain`.
