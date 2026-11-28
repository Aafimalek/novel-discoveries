# Lean-checked combined Frankl pair-fiber witness count

Lean now verifies that the canonical, extra mixed one-star, and proper
two-star witness families all contribute to a single lower bound on the
pair-avoiding fiber. The endpoint is
`FranklForcingFiber.leaf_pair_count_with_blocks_raw_and_mixed`.
Inputs must be actual outer witness indices; the result does not assume
unary stars, all-pair blocks, or a particular isolate count.

These modules build on the [checked raw-hole construction](../lean-two-star-witnesses/README.md).
The next bridge is to produce sufficiently many two-star witness indices
from the isolate-only atoms for every needed pair. The full five-isolate
exclusion is still a written proof, not an end-to-end Lean theorem.

Use pinned Lean 4.36.0, warnings as errors and one worker. Compile
`FranklPairBlockOpenExtras` then `FranklPairRawAndMixedCount`,
with the earlier ambient and raw pair-hole modules on `LEAN_PATH`.
The strict receipts print only the standard three axioms.
