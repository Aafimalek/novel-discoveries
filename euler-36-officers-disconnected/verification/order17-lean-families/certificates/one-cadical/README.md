# Pure-RUP LRAT for the corrected single-overlap CNF (computed, not Lean)

This certificate is for case 4 of the size-17 split (single overlap). It was made for kernel
replay: CaDiCaL writes LRAT directly, so it contains no RAT steps.

**Input.** The input is `sorted.cnf`, SHA-256
`b58594d91728de1e213e1dcbeff5e24f67b9c832dda9c1ca380f53bfcad4317b`, with 10,646 variables
and 22,739 clauses. It was built by `onecore.sh` from the pinned corrected formula
`one.noanchor.v2.cnf` (SHA-256 `64d28a8a…1b60`, see `../one-noanchor/`):
- It keeps the input clauses referenced as hints in the drat-trim LRAT of
  `../one-noanchor/`. The 1-based ids are in `core-ids.txt`, SHA-256
  `d0c18e1d6bc58e4db1d87e56593d8b49bebda1bc2006b0693d406d74380e1570`.
- It sorts them by length, ties by id.

Every row of `sorted.cnf` is therefore a row of the pinned formula, and a refutation of
`sorted.cnf` refutes the corrected formula. `core.cnf` is the same core, unsorted
(`c9d7bab8…0cee`).

**Steps.**
1. `kissat --plain --phase=0 sorted.cnf` reported `s UNSATISFIABLE` in 4,594 s with a
   1.4 GB DRAT. drat-trim then **timed out** at 14,000 s converting that DRAT to LRAT, so
   that route produced no certificate. Both runs are at the top of `pipeline.log`.
2. `cadical -q --lrat --no-binary sorted.cnf sorted.cadical.lrat` (CaDiCaL 2.1.3) reported
   `s UNSATISFIABLE`. The LRAT is 2,480,912,335 bytes, SHA-256
   `b698d37fab4265eb105c6dbf05eba2d799b27d7fcb94a239e5e4f56ce26852f1`.
3. `lrat-check sorted.cnf sorted.cadical.lrat` (drat-trim 2e3b2dc) reported `c VERIFIED` in
   174 s: 3,676,758 clauses added, 3,589,564 deleted, at most 170,390 live.

The script is `onecadical.sh` and the log is `pipeline.log`. The proof is not bundled
because of its size; it lives in `/var/tmp/claude-one/` on the build machine.

**Status.** This is a checked SAT certificate, not yet a Lean theorem. Replaying it in the
kernel hits the same size problem as the six hard case-3 formulas (`../../../order17-lean-two-groups/README.md`).
