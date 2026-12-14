# Follow-up: split hard cases and replay archived proofs

The first bounded pilot (Actions run 48490207491) lists 52 of its 60
branches as independently LRAT-checked on the runner, no witness, and
eight inconclusive with return code −25 (the file-size limit). This
covers all b branches of 29 out of that pilot's 33 anchor patterns.
It is not full coverage of order 17 and not a Lean proof.

This pass uses a separate job to regenerate every first-run input,
check the unit trace and exact input bytes, and replay its archived LRAT.
For the eight inconclusive branches, split by the two-paths connecting
same-side neighbors of the anchor. If a required pair is not already
covered by pinned arcs, any remaining two-path uses one fully specified
continuation arc outside the four neighbors and one not-yet-pinned arc.
Pin one of the latter possibilities and reduce by permutations of
exterior vertices with identical masks and identical prior pins.
This produces 26 cubes. For the last one-out branch (1,16,1), the
weighted sum of nonanchor repeat weights must be six; adding two per
repeat and halving gives a nonnegative Boolean cardinality equality
with target six. The model has exactly three repeats there.

The solver stores compressed LRAT to relieve the earlier proof size
limit. A checked certificate still concerns the particular encoded
subcase. A timeout, size-limit exit, or checker failure is not a
certificate. Any SAT assignment is checked against the entire input
and then against all 136 graph pairs.
