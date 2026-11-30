# Pure-RUP LRAT for the zero-overlap CNF (computed, not Lean)

This certificate is for case 5 of the size-17 split (zero overlap). Its formula is the
`zero.cnf` that the Lean geometry link `zero_geometry_model` targets.

**Input.** `zero.cnf`, SHA-256
`13b12a92c17b98960b714e6d8ec91396dc01b58f8eaaf10b675f0163709f86fc` (the pin in the families
README), with 10,646 variables and 62,824 clauses. This is the full formula, not a core.

**Steps.**
1. `cadical -q --lrat --no-binary zero.cnf zero.lrat` (CaDiCaL 2.1.3) reported
   `s UNSATISFIABLE` in 1,734 s, peak RSS 62 MB. The LRAT is 2,239,530,334 bytes, SHA-256
   `a7ef4ba5a2db96993b6e49dbd15d274454ee2dd0508dc65569d97ee46e05bbc6`.
2. `lrat-check zero.cnf zero.lrat` (drat-trim 2e3b2dc) reported `c VERIFIED` in 157 s:
   3,362,785 clauses added, 3,323,602 deleted, at most 159,238 live.

The script is `zerocadical.sh` and the log is `pipeline.log`. The proof is not bundled
because of its size; it lives in `/var/tmp/claude-zero-cad/` on the build machine.

**Independent check.** `kissat --plain zero.cnf` also reported `s UNSATISFIABLE`, in
7,894 s with a 1.25 GB DRAT (`/var/tmp/claude-zero/pipeline.log`).

**Status.** This is a checked SAT certificate, not yet a Lean theorem. Kernel replay faces
the same size problem as case 3 (`../../../order17-lean-two-groups/README.md`).
