# Exact thresholds for high-multiplicity Golomb rulers

Gupta and O’Bryant ask how tightly one can pack **g + b** integer marks on a ruler when any one distance may be measured by at most **g** pairs. The shortest conceivable length is **g + 2b − 2**. Their Problem 4 asks for the first **g** at which this length is possible, then asks what happens one step below it. [Original problem, §7, item 4](https://arxiv.org/abs/2605.14229)

**Result for every size** (kernel-checked in Lean for every b ≥ 1 with no hypotheses, see the table below; the paper also gives an independent written computer-assisted proof). For **b ≥ 2**, the threshold is the sum of the first **b** entries of **0, 1, 1, 2, 2, 2, 3, 3, 3, 3, …**, where each integer **j** occurs **j + 1** times. At **b = 1** the threshold is 1. For every **b ≥ 3**, reducing both the threshold and the number of marks by one leaves the minimum diameter unchanged. For example, 172 marks with cap 140 and 171 marks with cap 139 both have minimum length 202. [Paper (PDF)](paper/padded-rulers.pdf) · [LaTeX](paper/padded-rulers.tex) · [Uniform argument](paper/uniform.tex) · [aiXiv:2612.02959](https://aixiv.online/abs/2612.02959)

**How the proof covers infinitely many sizes.** The lower bound follows from counting consecutive gaps and the two ends. For the matching construction, cut a prefix of Williams’s gap schedule according to its parity and final run. At short distances the ends can be counted explicitly. At longer distances the cut can add only a bounded number of pairs near the join and the ends. Williams’s quantitative estimates absorb that change in every band at every height **h ≥ 216**. Exact enumeration handles the intervening heights. Avoiding the midpoints of nearby holes gives a mark whose removal proves the second optimum. The paper gives the bounds and all transitions between ranges. The Lean proof replaces Williams’s estimates by its own bounds on the literal cut word: row-by-row families of arithmetic-progression pairs, generated band certificates for 3h < d < 264h at h ≥ 60, a symbolic bound beyond 264h, and kernel-evaluated pair counts for 16 ≤ h ≤ 59.

**Prior work.** Akwei gives exact thresholds through 31 and one-below diameters through 12. The December 1 OEIS entry credits the lower bound and lists the all-size formula as a conjecture. A December 7, 2026 search of arXiv, DataCite and OEIS located no previous all-size solution. Our argument relies on Williams’s explicit AW schedules and her quantitative estimates for their distance counts. [Akwei](https://doi.org/10.5281/zenodo.24373974) · [OEIS revision](https://github.com/oeis/oeisdata/blob/cb8e17da1db254f290c44a12186e44dfb184986d/seq/A400/A400044.seq) · [Williams](https://doi.org/10.5281/zenodo.24362078)

## Lean status at a glance

| Statement | Lean theorem | Status |
| --- | --- | --- |
| Both parts of Problem 4 for every 1 ≤ b ≤ 496 | `Golomb.problem4_upTo496`, `Golomb.problem4_sets_upTo496` | **Kernel-checked, unconditional** |
| **Both parts for every b ≥ 1** | `Golomb.problem4`, `Golomb.problem4_sets` | **Kernel-checked, unconditional** |
| The same, with g₀(b) = 2·C(k−1,3) + (k−2)(b − C(k−1,2)) for C(k−1,2) < b ≤ C(k,2), b ≥ 2 | `Golomb.problem4_sets_closed`, `Golomb.g0_closed` | Kernel-checked |
| Part 2 at b ≤ 2 would need g₀(b) − 1 = 0, outside the problem; with g = 0 admitted it fails at b = 1 | `Golomb.part2_small` | Kernel-checked |
| Short distances d ≤ 3h on the literal cut word (Lemma 3) | `Golomb.shortBound` | Kernel-checked |
| Construction facts for b ≥ 497 (inventory, size, endpoints, holes, span, spacing) and the deletion step | `Golomb.uniformAt` | Kernel-checked |
| Long distances b + 2k ≤ d ≤ 2b on the literal word | `Golomb.highBand` | Kernel-checked |
| `MidBound`: `burden w d + 1 < d` for 3h < d < b + 2k on the literal word | `Golomb.AW.midBound` | Kernel-checked |
| — of which 16 ≤ h ≤ 59 | `Golomb.AW.small_ok`, `SmallChecks*.lean` | Kernel-checked (kernel-evaluated pair counts) |
| — of which h ≥ 60, 3h < d < 264h | `Golomb.AW.coverO`, `coverE` (`MidCover.lean`, generated band modules) | Kernel-checked |
| — of which h ≥ 60, d ≥ 264h | `Golomb.AW.crudeO`, `crudeE` | Kernel-checked |

The `_sets` versions state Problem 4 in the paper's own terms: finite sets of integers, ordered pairs (a, b) with b − a = d, and diameter max − min. `Sets.GEq_iff` proves this equivalent to the Boolean-word encoding. All theorems report only `propext`, `Classical.choice` and `Quot.sound`. `MidBound` is a `def … : Prop` in `Middle.lean`; `midBound` proves it, and `problem4_of`, `problem4_sets_of` keep the earlier form that takes it as a hypothesis. `middleBound_of` combines it with `highBand` to give the original `MiddleBound`. `check_residual.py` still tests `MiddleBound` in exact Lean form for every t at 16 ≤ h ≤ 40 and for sampled t at h = 50, 64, 80, 100, as an independent numerical check.

### How `MidBound` is proved

- **Cut transfer.** `burden_t2` (`Boundary.lean`) bounds the burden for t ≥ 2 by `rowsBound`, which does not depend on t: the pair count of the rows-part marks plus terms for the terminal marks and the two ends. `burden_t1` (`T1.lean`) treats t = 1, where the odd cut moves the top row behind the terminal gap. One allowance `bnd` covers both (`rowsBound_of_bnd`, `t1_of_bnd`).
- **Row families.** Each row is four arithmetic progressions (`Marks.lean`). Pairs inside a row or into the next row are sorted by phase pair and index lag (`Families.lean`, `APCount.lean`, `RowFamilies.lean`). Unequal steps give an interval of rows, equal steps pin one row, and longer jumps start in the first rows (`FamLemmas.lean`, `BandCore.lean`).
- **h ≥ 60, 3h < d < 264h.** `gen/generate_bands.py` writes 65 band certificates per parity on d/h ∈ [3, 264] and line certificates for d = 2k (both parities) and d = 3k (even): about 22,000 linear family bounds, each proved by `omega` from the family lemmas. `MidCover.lean` chains them (`coverO`, `coverE`).
- **h ≥ 60, d ≥ 264h.** `Crude.lean` uses symbolic labels: one lag per row for unequal-step and next-row pairs, at most h − ℓ for an equal-step lag, and a quadratic inequality in Q = d/(12h) ≥ 22.
- **16 ≤ h ≤ 59.** `SmallCore.lean` reads every exact pair count from one product of two packed integers (`pairCount_eq`); `smallCheck` is evaluated by `decide +kernel` in `SmallChecks0..7.lean`. The worst margin is 3, at h = 16 and d = 2k.

## Reproduction

From this directory, on Linux with Python 3, a C++17 compiler and Lean 4.36.0:

```sh
python3 construct.py
sha256sum -c SHA256SUMS
python3 verify.py
g++ -O3 -std=c++17 finite.cpp -o /tmp/padded-rulers
/tmp/padded-rulers
python3 uniform.py
python3 check_residual.py 16 17 18
JOBS=3 ./build.sh        # every Lean module, the finite base b=61..496, the MidBound certificates and Problem4.lean
g++ -O3 -std=c++17 audit.cpp -o /tmp/golomb-audit
/tmp/golomb-audit
python3 audit_events.py
g++ -O3 -std=c++17 audit_large.cpp -o /tmp/golomb-audit-large
python3 audit_large_inputs.py | /tmp/golomb-audit-large
```

`build.sh` regenerates the band certificates, checks that the generated `MidCover.lean` and `SmallChecks*.lean` equal the committed copies, and ends by checking the axiom reports of `problem4`, `problem4_sets`, `problem4_upTo496`, `problem4_sets_upTo496`, `problem4_of`, `problem4_sets_of`, `problem4_sets_closed`, `g0_closed` and `part2_small`. It greps every source and generated file for `sorry`, `axiom`, `native_decide`, `implemented_by`, `@[extern]`, `skipKernelTC`, `addDecl`, `run_cmd` and `unsafe`. Right after compiling each module (including every case, band module, kernel-check file and `Problem4` itself) it runs `leanchecker`, which re-runs the kernel on every declaration stored in the `.olean`; CI does the same in each job. It first runs a negative control: `checks/Smuggle.lean` adds a proof of `False` with `debug.skipKernelTC`, which `lean` accepts and `#print axioms` reports as axiom-free, and the build stops unless `leanchecker` rejects it. The 436 finite-base cases need up to 2.6 GB each, the 28 band modules about 1.2 GB each, and the kernel checks at h = 59 between 3 and 6 GB (build.sh caps both at 8 GB). CI shards the finite base, the band modules and the eight kernel-check files, and assembles the main theorem in a final job.

To construct the actual two optimal rulers for a chosen parameter, run `python3 witness.py 1000` with the desired positive integer. The output lists the holes in the interval from zero to the reported diameter. The complement is the set of marks. A null second list means the reduced cap would be zero.

| Evidence | What it establishes |
| --- | --- |
| Written proof | The universal construction, both lower bounds, the short-distance count, the transfer from full words to cut prefixes, the extension of Williams’s large-distance estimate and the midpoint deletion argument. This is a research manuscript awaiting independent mathematical review. |
| Certified computation | `verify.py` counts all distances on both rulers for every **4 ≤ b ≤ 512** by two methods. `finite.cpp` verifies both parities at all heights **16 through 215**, checking every prefix directly wherever a common upper bound is insufficient. |
| Exact rational arithmetic | `uniform.py` checks **3,152 bands and six exceptional lines** for all heights **h ≥ 216**. The smallest spare allowance at the cutoff is **2/151**. |
| Kernel-checked | `Problem4.lean` assembles both parts. `Short.lean` proves the short-distance lemma for the literal word. `Schedule.lean`, `Spacing.lean` and `Uniform.lean` prove the construction facts. `FiniteSmall.lean` proves both exact optima for each **4 ≤ b ≤ 32** with the Boolean-word predicate. The sparse checker in `FiniteSparse.lean` proves both exact optima for each **33 ≤ b ≤ 40**. The packed histogram checks **41 ≤ b ≤ 60** and an isolated test at **b = 100**. The smaller admissible cases are in `Deletion.lean`. |
| Other kernel-checked components | `Ruler.lean` checks the two actual rulers at **b = 32**. `Transfer.lean` verifies the long-distance arithmetic for unbounded heights and the two deletion-budget implications. `Foundations.lean` proves both lower bounds for every Boolean word, the closed-form arithmetic and the exact complement identity. `Deletion.lean` proves existence of a deletable mark under explicit packing and slack conditions and states both optimization conclusions. `Cut.lean` bounds the new pairs introduced by a cyclic cut. `Bands.lean` checks all 3,158 archived numerical inequalities in the kernel and proves their transfer to all heights. |

**Independent computational audit.** `audit.cpp` generates the four arithmetic progressions per row, counts by index lag, and rechecks disputed prefixes by translating circular coordinates. It verified 26,724,200 full-word distances and 5,504 prefix-distance checks. `audit_events.py` rederives the parametric events from row coordinates and compares their canonical digests. Use `--reference PATH` to compare the entire dictionaries directly against the pinned Williams source directory. Both parities matched in the direct comparison. The separate large-instance check verifies both optimal witnesses at 16 selected cutoffs, spanning the two parities and the three cut types at heights 216 and 257. These are stress tests, not the universal proof.

**Formalization status.** See the table above. Both parts of Problem 4 are kernel-checked for every b ≥ 1. The Lean proof of `MidBound` is independent of the written one. The written proof uses the cut transfer (Lemma 4), Williams's Appendix B estimates for 3h < d < 200h, her extended Lemma 4 for longer distances and `finite.cpp` for 16 ≤ h ≤ 215; the Lean proof uses none of them. `Bands.lean` still checks only the rational arithmetic on her recorded bounds. The written argument awaits independent mathematical review.

The local replay used Python 3.13.17, GCC 15.2.0 and Lean 4.36.0. The procedures are deterministic. The Lean axiom audits reported only `propext`, `Quot.sound`, and `Classical.choice`. The manifest hashes sources, certificates and the PDF.

**External certificate.** `williams-middle.json` is an unmodified copy of Ariel Williams’s `MIDDLE_CERTIFICATE.json` from the AW supplement, under CC BY 4.0. Its SHA-256 is pinned in `uniform.py`. To regenerate its original rational bounds independently, unpack `Exact_LM_Rulers_Support.zip` from the cited deposit and run `python independent_bounds.py` in `docs/research/sidon/evidence/lm_all_n_20261118/`. We ran that replay for both parities before applying the additional cut allowances. [Source and supplement](https://doi.org/10.5281/zenodo.24362078)

Aafi Khan Malek directed the project. OpenAI Codex assisted with literature search, mathematics, verification, software and writing. Anthropic's Claude (Claude Code) independently audited the argument against the original problem. It wrote the Lean assembly (`Uniform.lean`, `Problem4.lean`, `Sets.lean`, `generate_finite_base.py`), the Lean proof of the short-distance lemma (`Short.lean`), the repairs to `Spacing.lean`, the residual test `check_residual.py`, and the Lean proof of `MidBound` (`Boundary.lean` through `MidProof.lean`, the generators in `gen/` and the kernel checks).

### The finite base

`PackedRanges.lean` checks only the nearby holes at each end, and checks short batches of distances separately. `generate_packed_cases.py b b --block-size 32` emits the proof for one b, and `generate_finite_base.py` emits `FiniteBase.lean`. That file imports all 493 witness theorems for 4 ≤ b ≤ 496 and proves `finiteBase : ∀ b, 4 ≤ b → b ≤ 496 → Optima b (g0 b)` against the closed form `g0`. The previous separate pilot at b = 100 (`PackedPilot.lean`) is kept only as a regression test.
