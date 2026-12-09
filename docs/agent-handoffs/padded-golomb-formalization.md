# Golomb ruler formalization

The all-size written theorem and the Lean project are in `padded-golomb-rulers/` on PR #32. The paper states a computer-assisted proof. Both optimization claims are now kernel-checked at every size; see the last section.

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

## Status after the Claude Code pass (7 December 2026)

Items 1 and 3 above are done; item 2 is the only open dependency.

- `Schedule.lean` and `Spacing.lean` (recovered from the Codex worktree and
  repaired) prove inventory, sizes, endpoints, hole count and two-gap spacing
  for the literal cut word `AW.witnessWord`.
- `Short.lean` proves `ShortBound` (d ≤ 3h) for the literal word at every
  h ≥ 16 and t, without Williams's estimates. `shortGeneric` reduces the burden
  to interior single gaps, interior adjacent pairs and four end terms; the row
  lemmas bound adjacent-pair sums by 2h − 2 (odd k) or 2h (even k).
- `Uniform.lean` discharges every hypothesis of `optimaOfSpacedConstruction`
  except `MiddleBound`. `FiniteBase.lean` (generated by
  `generate_finite_base.py`) imports the 493 witnesses for 4 ≤ b ≤ 496.
- `Problem4.lean`: `problem4_upTo496` is unconditional; `problem4` takes
  `MiddleBound` as its only hypothesis. `Sets.lean` proves the Boolean-word
  encoding equivalent to the paper's integer-set definition, and
  `problem4_sets*` restate both theorems in those terms.
- `build.sh` is the single entry point; the finite-base workflow uploads the
  436 case `.olean` files and a final job assembles `Problem4.lean`.

The one open lemma, verbatim from `Uniform.lean`:

    def MiddleBound : Prop :=
      ∀ (even : Bool) (h t d : Nat), 16 ≤ h → 0 < t → t < cutoff even h →
        3*h < d → d ≤ 2*(slots (cutoff even h - 1) + t) →
          burden (witnessWord even h t) d + 1 < d

Its written proof has three unformalized inputs: the cut transfer
(the lemma labelled `cut` in `uniform.tex`, Q ≤ r* + 3(⌊d/h⌋+2)), Williams's band and Lemma 4
estimates for the full word at h ≥ 216, and `finite.cpp` for 16 ≤ h ≤ 215
(b up to about 93,000). `check_residual.py` passes it in exact Lean form for
every t at 16 ≤ h ≤ 40 and sampled t up to h = 100; that is evidence only.

The Codex worktree at `~/.codex/worktrees/padded-golomb` still holds
untracked `Schedule.lean` and `Spacing.lean`; they now conflict with the
tracked versions, so remove or move them before pulling.

### Notes toward `MiddleBound`

Measured on the literal cut word at t = k − 1 (h = 40 and 80, both parities;
FFT count, not a proof), the slack `d − 2 − burden(d)` divided by h is about
0.35 at d = 2k, at least 1.35 for 3h < d < 4h, about 3 for 5h ≤ d < 7h, and
then grows roughly like d/h − 5. So `MiddleBound` is tight only near
d ∈ (3h, 5h). Almost all hole pairs at middle distances lie in one row:
at h = 40 and d = 4h+2, 144 of 145 full-word pairs are in one row.

In odd row a (c = h+1, G = c+a, f = 4c+2a) the marks after the leading c
form four progressions: Q0_j = S+c+(j−1)f and Q1_j = Q0_j+G with step f,
and Q2_j = S+2c+G−1+(j−1)(f−1), Q3_j = Q2_j+G with step f−1. Same-step pairs
occur only at d ∈ {nf, nf±G, n(f−1), n(f−1)±G}. For fixed d and n, each type
fixes a, and parity or divisibility rules out at least one of each pair
{nf, n(f−1)}, {nf+G, n(f−1)+G}, {nf−G, n(f−1)−G}. Cross-step pairs give at
most one solution per row and type, and they need d ≳ 6h. A hand proof
would bound these row events, the adjacent-row events, the seam (cut lemma)
and E(d) uniformly in h. Williams's certificate and `finite.cpp` would then
no longer be needed.

### Update: `MiddleBound` narrowed to `MidBound`

`Middle.lean` proves `highBand` (b + 2k ≤ d ≤ 2b). Hole pairs and holes near
the right end have disjoint left endpoints, and two-gap packing handles the
left end. `problem4` now assumes only

    def MidBound : Prop :=
      ∀ (even : Bool) (h t d : Nat), 16 ≤ h → 0 < t → t < cutoff even h →
        3*h < d → d < (slots (cutoff even h - 1) + t) + 2*cutoff even h →
          burden (witnessWord even h t) d + 1 < d

Exact burden counts (every t at h = 16, 30, 60; t ∈ {1, 2, k/2, k−1} at
h = 100, 200) give a maximum burden/h of about 2.7–3.7 for 3h < d ≤ 5h,
about 3–3.5 for d ≤ 10h, and at most about 9.7 anywhere. The only tight spot
is d = 2k at t = k − 1, with slack 5 at h = 16. Rough estimates suggest
that crude progression bounds fail at small h. At h = 16 and d = 20h, three
terms together exceed the slack of about 238 (this is an estimate, not a
check):
- adjacent rows: about 25(d/6h + 2);
- same-step chains: about d/6 + 2h;
- cross-step events: about 16(h/2m + 1).
A proof probably needs exact row-event counts up to about 20h. The suggested next step is the
window method of `Short.lean` with windows of 5 (5-runs exceed 5h), which
settles 3h < d ≤ 5h exactly.

## Update: `MidBound` proved (8 December 2026, Claude Code)

`problem4` and `problem4_sets` in `Problem4.lean` no longer take a
hypothesis; `problem4_of` and `problem4_sets_of` keep the conditional form.
`MidProof.lean` proves `Golomb.AW.midBound : MidBound`.

- `Boundary.lean`, `T1.lean`: the cut word's burden is bounded by the
  rows-part pair count plus end and terminal terms (`burden_t2` for t ≥ 2,
  independent of t; `burden_t1` for t = 1). `BandCore.bnd` is one allowance
  for both.
- `Marks.lean` through `BandCore.lean`: rows as four progressions, pairs by
  phase pair and lag, family row sums (`rowsPair_le_famO/E`).
- `gen/generate_bands.py` writes `GenFam*`, `GenSpk*`, `GenVar*`, `Bands*`
  and `MidCover.lean`: 65 bands per parity on d/h ∈ [3, 264] plus the lines
  d = 2k (both) and d = 3k (even), for h ≥ 60. Each band fact is one omega
  over a single-candidate family lemma (`GenVar*`), written as
  `x * D + (neg) ≤ pos` on a common grid D = 27720 (bounds are rounded up
  onto it when the exact denominator is large). Facts are summed per
  cluster (one phase pair, or one spike group type) by a balanced
  `addFacts` tree; the cluster statement is that exact sum, so it closes
  with `exact`. The main theorem sums the ~30 cluster bounds the same way and
  runs omega on one generalized variable. Lines j ≥ 4 are absorbed by
  bounding the k | d term by k − 3. Build files are generated into the build
  directory; only `MidCover.lean` and `SmallChecks*.lean` are committed and
  compared.
- `Crude.lean`: d ≥ 264h with symbolic labels.
- `SmallCore.lean`, `SmallChecks*.lean`: 16 ≤ h ≤ 59 by `decide +kernel` on
  exact pair counts read from one packed product.

Pitfalls met (each cost hours):
- omega is slow or loops on nested min/max/if, hence the single-candidate
  variants; it cannot see through non-literal division, so generalize first.
- Many facts with different denominators make omega's eliminations grow
  (the exact common denominator reached 10^34), hence the fixed grid.
- `x * 27720 + a + b` parses as `(x * 27720 + a) + b`; unifying it with
  `?x * D + ?n` makes Lean unfold `x * 27720` one step at a time. Always
  parenthesize: `x * D + (a + b)`.
- omega hits `maxRecDepth` when a hypothesis and the goal differ only in how
  a sum with a large literal is bracketed (`c + a + K` vs `c + (a + K)`).
- omega is slow when it has to substitute an equation between big sums;
  `subst` first.
- Long linear `Nat.add_le_add` chains hit `maxRecDepth`; use balanced trees.
- Background tool commands stop after two hours, which orphans their Lean
  children; check for stray processes before trusting logs or `.olean` files.

Build cost (8 logical CPUs, 16 GB, heavily loaded): band modules 5 to 60
minutes and about 1.2 GB each; the eight `SmallChecks` files 5 to 90 minutes
each; `smallCheck` at h = 59 about four minutes alone. Local verification
loaded the 436 finite-base case `.olean` files built by CI run 47864335613.

## Update: independent checks (9 December 2026, Claude Code)

- The Lean statement was re-read against §7 item 4 of arXiv:2605.14229:
  threshold over positive g, ordered pairs, diameter max − min, and an
  explicit (non-circular) `g0`. Table 1 of the paper agrees for 3 ≤ b ≤ 12.
- `Problem4.lean` adds `g0_closed` (the paper's closed form equals `g0`),
  `problem4_sets_closed` and `part2_small` (b ≤ 2 needs g = 0).
- `build.sh` and every CI job run `leanchecker` on each module right after
  compiling it. `checks/Smuggle.lean` is a negative control: a `False`
  theorem added with `debug.skipKernelTC` passes `lean` and `#print axioms`
  but must be rejected by `leanchecker`.
- Pitfall: `leanchecker` finds no module when one `LEAN_PATH` entry contains
  another; keep library and output directories disjoint.
- `nanoda_bin` (bundled with the toolchain) needs a larger main-thread stack
  on Windows for the kernel-evaluated checks; patch `SizeOfStackReserve` in a
  copy of the binary. `leanexport Problem4 -- Golomb.problem4_sets …` writes
  about 2.9 GB.
