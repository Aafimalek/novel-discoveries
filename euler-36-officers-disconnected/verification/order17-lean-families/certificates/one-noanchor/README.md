# Certificate for the corrected single-overlap CNF (computed, not Lean)

Formula: `drop-anchor-order.py ../../../order17-exact/single-overlap/sources/min2_f17.py one OUT`
(archived `one` CNF minus the four rows `-D[1,0][d] ∨ D[1,1][d]`, `d=3..6`),
SHA-256 `64d28a8a15f4b6aab5d85e9c003bed14659127ad522b9f8155b5987cc9ac1b60`,
10,646 variables, 74,806 clauses.

1. `kissat --no-binary one.noanchor.v2.cnf one.noanchor.v2.drat` (Kissat 4.0.4):
   `s UNSATISFIABLE`, 1,279.6 s, DRAT 721,946,513 bytes (`one-noanchor.kissat.log`).
2. `drat-trim CNF DRAT -L LRAT -t 40000` (drat-trim 2e3b2dc): `s VERIFIED`,
   22,739 core clauses, 1,653,940 core lemmas, 157,122,854 resolution steps,
   10,037 RAT lemmas (`one-noanchor.trim2.log`).
3. `lrat-check CNF LRAT`: `c VERIFIED` (`one-noanchor.lratcheck2.log`;
   the per-clause WARNING lines were removed from the committed copy).

Hashes of the proof files are in `one-noanchor.sha256`; the proofs are not bundled.
`one-noanchor.trim.log` / `one-noanchor.lratcheck.log` record a first drat-trim
run with `-U` that stopped with "RUP check failed" at proof line 4,401,474
(no LRAT produced). The same proof file verifies without `-U`, as in the archived
`order17-exact` replays.
