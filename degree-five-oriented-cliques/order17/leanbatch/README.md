# Kernel proof replays

The first 139-clause real unit core was proved in Lean by direct
Boolean reasoning ([check](https://github.com/Aafimalek/novel-discoveries/actions/runs/48502521096/job/149000092133)).
The stock whole-trace evaluator did not reduce on that input; that
does not invalidate the external LRAT check. This batch tests the
same explicit proof strategy for the 147 raw unit refutations.

For an additional non-unit example, case (1,29), the recorded RUP
proof was transported back to the original unprocessed CNF, including
unit preprocessing, and independently checked against that raw CNF.
Its 234 input clauses and the relevant resolution and weakening
steps are retained in `raw-1-29-core.json`. Input nodes use original
raw clause IDs. `make_resolution.py` prepares a direct, kernel-
checked Lean derivation from this data. The workflow makes no claims
about successful replay until the kernel check and axiom audit pass.

Core refutations are only one layer. The end-to-end graph theorem
still requires the Lean case reductions, correctness of the
encoding and linkage to the full CNF, and all other certificate
replays. No extra axioms or native-code assertion are used for
the requested kernel checks.
