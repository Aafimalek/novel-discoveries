# Golomb ruler formalization

The all-size written theorem and the Lean project are in `padded-golomb-rulers/` on PR #32. The paper states a computer-assisted proof. Unconditional kernel-checked theorems for both optimization claims at every size are outstanding.

## What has been proved in Lean

`Foundations.lean` uses Boolean words and counts actual aligned pairs. It proves the padded complement identity, both universal lower bounds, and the equivalence between cutoff-weight arithmetic and the cubic formula. `Deletion.lean` defines the two optimization problems, formalizes the deletion argument, and proves `optimaOfSpacedConstruction` for a supplied word under explicit hypotheses. The small endpoint cases are `thresholdOne`, `thresholdTwo`, and `bothThree`. `Cut.lean` gives the abstract cyclic seam count and the two-match bound for the long-distance extension. `Bands.lean` reads the archived bounds, checks each allowance with kernel reduction and proves the transfer to arbitrary heights. Its `full` premise is the bound on the actual full-word count. FiniteSmall.lean now proves both exact optima for every explicit case from 4 through 32. FiniteCore.lean bridges the two finite word checks to the optimization conclusions.

## Outstanding dependencies

1. Define the literal AW word and the three prescribed cuts in Lean. Relate its sorted prefix coordinates to the Boolean word and to the local-coordinate lists of `Cut.seam`. Prove the inventory, endpoint, two-gap spacing and short-distance inequalities for that word.
2. For the middle range, prove that enumeration by within-row, adjacent-row, terminal and other crossing runs bounds the actual distance count. Lift the affine event bounds and their sums to the archived band and exceptional-line ordinates. The independent Python event reconstruction and Williams's replay establish agreement at the computation level. `Bands.transfer` starts after this step. For the long range, connect the decomposition into four progressions to the actual word, including the count of overlapping row pairs and the within-row estimate.
3. Supply sound kernel certificates for the base witnesses from 101 through 496 except 150 and 496 and intermediate heights. The existing Python/C++ computations and independent C++ replay are not proofs of those universal implications in Lean. Then apply `optimaOfSpacedConstruction` in the uniform cases and use `cutExists` to cover every positive parameter.

The README gives the verification commands. All implemented theorem audits use only the repository's permitted axioms. Keep the unconditional all-size lower bounds distinct from the conditional upper-bound reduction when describing progress.

## Independent replay

Both included finite implementations were replayed. The Williams supplement
was also downloaded separately from Zenodo record 24362078. Its numerical
certificate is byte-identical to the copy in this PR. Williams's independent
replay checked the 1,576 bands for each parity and all six exceptional lines.
The reconstructed event dictionaries matched the original supplement in the
direct comparison. These are computational checks, not a replacement for
the remaining Lean soundness proofs or journal peer review.

The Codex transcript reports edits to Schedule.lean and Spacing.lean that
are not present at the first public PR head. The finite modules are
independent of both; recover those two local files before replacing them.

## Sparse certificate checker

SparseCore.lean connects the ordered list of hole coordinates to the
actual Boolean-word pair and boundary counts. SparseHistogram.lean proves
the truncated difference histogram counts exactly the contributing hole
pairs. FiniteSparse.lean uses the checker for both optima at b = 33..40.
The executable histogram is cheaper than counting mark pairs across the
whole word. Kernel normalization is still expensive on large rows; a
separate sparse replay checked b = 33..496 but is not Lean formalization
of the unchecked rows.

PackedHistogram.lean encodes the distance frequencies as digits of one
natural number. The radix is one more than the number of holes, and Lean
proves no digit overflow using the sorted-coordinate count. The emitted
natural number is recomputed by definitional equality; the generator is
not trusted. PackedBatch.lean checks both exact optima at b = 41..60,
and PackedPilot.lean checks b = 100. The remaining large rows may require
splitting the reflection into smaller blocks to manage kernel memory.

## Chunked finite reflection and the row-overlap estimate

PackedRanges.lean keeps only coordinates close enough to an end and
splits the distance inequalities into small independent kernel checks.
The kernel replay passed every b = 61..99 and both larger tests at b = 150 and b = 496. The new finite-base workflow
generates every statement for b = 61..496 and partitions them into
37 jobs; do not report any shard until its job has succeeded.

Rows.lean proves the 2H overlapping-interval bound for a translated
disjoint row list and the corresponding 64H bound when each overlap
contributes at most 32 pairs. This formalizes the charging step of the
long-distance proof, under the abstract row hypotheses. Constructing the
actual rows and their progression decomposition from the AW word is a
different obligation, still not discharged by this module.
