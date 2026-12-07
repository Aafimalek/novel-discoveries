# Exact thresholds for high-multiplicity Golomb rulers

Gupta and O’Bryant ask how tightly one can pack **g + b** integer marks on a ruler when any one distance may be measured by at most **g** pairs. The shortest conceivable length is **g + 2b − 2**. Their Problem 4 asks for the first **g** at which this length is possible, then asks what happens one step below it. [Original problem, §7, item 4](https://arxiv.org/abs/2605.14229)

**Claimed result for every size** (written computer-assisted proof; in Lean, unconditional for b ≤ 496 and conditional on one named lemma beyond, see the table below). For **b ≥ 2**, the threshold is the sum of the first **b** entries of **0, 1, 1, 2, 2, 2, 3, 3, 3, 3, …**, where each integer **j** occurs **j + 1** times. At **b = 1** the threshold is 1. For every **b ≥ 3**, reducing both the threshold and the number of marks by one leaves the minimum diameter unchanged. For example, 172 marks with cap 140 and 171 marks with cap 139 both have minimum length 202. [Paper (PDF)](paper/padded-rulers.pdf) · [LaTeX](paper/padded-rulers.tex) · [Uniform argument](paper/uniform.tex)

**How the proof covers infinitely many sizes.** The lower bound follows from counting consecutive gaps and the two ends. For the matching construction, cut a prefix of Williams’s gap schedule according to its parity and final run. At short distances the ends can be counted explicitly. At longer distances the cut can add only a bounded number of pairs near the join and the ends. Williams’s quantitative estimates absorb that change in every band at every height **h ≥ 216**. Exact enumeration handles the intervening heights. Avoiding the midpoints of nearby holes gives a mark whose removal proves the second optimum. The paper gives the bounds and all transitions between ranges.

**Prior work.** Akwei gives exact thresholds through 31 and one-below diameters through 12. The December 1 OEIS entry credits the lower bound and lists the all-size formula as a conjecture. A December 7, 2026 search of arXiv, DataCite and OEIS located no previous all-size solution. Our argument relies on Williams’s explicit AW schedules and her quantitative estimates for their distance counts. [Akwei](https://doi.org/10.5281/zenodo.24373974) · [OEIS revision](https://github.com/oeis/oeisdata/blob/cb8e17da1db254f290c44a12186e44dfb184986d/seq/A400/A400044.seq) · [Williams](https://doi.org/10.5281/zenodo.24362078)

## Lean status at a glance

| Statement | Lean theorem | Status |
| --- | --- | --- |
| Both parts of Problem 4 for every 1 ≤ b ≤ 496 | `Golomb.problem4_upTo496`, `Golomb.problem4_sets_upTo496` | **Kernel-checked, unconditional** |
| Both parts for every b ≥ 1 | `Golomb.problem4 (Mid : MidBound)`, `Golomb.problem4_sets` | Kernel-checked **from one open hypothesis** |
| Short distances d ≤ 3h on the literal cut word (Lemma 3) | `Golomb.shortBound` | Kernel-checked |
| Construction facts for b ≥ 497 (inventory, size, endpoints, holes, span, spacing) and the deletion step | `Golomb.uniformAt` | Kernel-checked |
| Long distances b + 2k ≤ d ≤ 2b on the literal word | `Golomb.highBand` | Kernel-checked |
| **`MidBound`**: `burden w d + 1 < d` for 3h < d < b + 2k on the literal word | — | **Open in Lean**; written computer-assisted proof via Williams's estimates and `finite.cpp` |

The `_sets` versions state Problem 4 in the paper's own terms: finite sets of integers, ordered pairs (a, b) with b − a = d, and diameter max − min. `Sets.GEq_iff` proves this equivalent to the Boolean-word encoding. All theorems report only `propext`, `Classical.choice` and `Quot.sound`. `MidBound` is a `def … : Prop` in `Middle.lean` and appears as an explicit hypothesis, never as an axiom; `middleBound_of` combines it with `highBand` to give the original `MiddleBound`. `check_residual.py` tests the full `MiddleBound` in exact Lean form for every t at 16 ≤ h ≤ 40 and for sampled t at h = 50, 64, 80, 100; every case passes. That is evidence, not proof.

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
JOBS=3 ./build.sh        # every Lean module, the finite base b=61..496 and Problem4.lean
g++ -O3 -std=c++17 audit.cpp -o /tmp/golomb-audit
/tmp/golomb-audit
python3 audit_events.py
g++ -O3 -std=c++17 audit_large.cpp -o /tmp/golomb-audit-large
python3 audit_large_inputs.py | /tmp/golomb-audit-large
```

`build.sh` ends by checking the axiom report of `problem4` and `problem4_upTo496` and grepping every source and generated case for `sorry`, `axiom`, `native_decide`, `implemented_by` and `@[extern]`. The 436 generated cases need up to 2.6 GB each. CI shards them across 37 runners and assembles the main theorem in a final job.

To construct the actual two optimal rulers for a chosen parameter, run `python3 witness.py 1000` with the desired positive integer. The output lists the holes in the interval from zero to the reported diameter. The complement is the set of marks. A null second list means the reduced cap would be zero.

| Evidence | What it establishes |
| --- | --- |
| Written proof | The universal construction, both lower bounds, the short-distance count, the transfer from full words to cut prefixes, the extension of Williams’s large-distance estimate and the midpoint deletion argument. This is a research manuscript awaiting independent mathematical review. |
| Certified computation | `verify.py` counts all distances on both rulers for every **4 ≤ b ≤ 512** by two methods. `finite.cpp` verifies both parities at all heights **16 through 215**, checking every prefix directly wherever a common upper bound is insufficient. |
| Exact rational arithmetic | `uniform.py` checks **3,152 bands and six exceptional lines** for all heights **h ≥ 216**. The smallest spare allowance at the cutoff is **2/151**. |
| Kernel-checked | `Problem4.lean` assembles both parts. `Short.lean` proves the short-distance lemma for the literal word. `Schedule.lean`, `Spacing.lean` and `Uniform.lean` prove the construction facts. `FiniteSmall.lean` proves both exact optima for each **4 ≤ b ≤ 32** with the Boolean-word predicate. The sparse checker in `FiniteSparse.lean` proves both exact optima for each **33 ≤ b ≤ 40**. The packed histogram checks **41 ≤ b ≤ 60** and an isolated test at **b = 100**. The smaller admissible cases are in `Deletion.lean`. |
| Other kernel-checked components | `Ruler.lean` checks the two actual rulers at **b = 32**. `Transfer.lean` verifies the long-distance arithmetic for unbounded heights and the two deletion-budget implications. `Foundations.lean` proves both lower bounds for every Boolean word, the closed-form arithmetic and the exact complement identity. `Deletion.lean` proves existence of a deletable mark under explicit packing and slack conditions and states both optimization conclusions. `Cut.lean` bounds the new pairs introduced by a cyclic cut. `Bands.lean` checks all 3,158 archived numerical inequalities in the kernel and proves their transfer to all heights. |

**Independent computational audit.** `audit.cpp` generates the four arithmetic progressions per row, counts by index lag, and rechecks disputed prefixes by translating circular coordinates. It verified 26,724,200 full-word distances and 5,504 prefix-distance checks. `audit_events.py` rederives the parametric events from row coordinates and compares their canonical digests. Use `--reference PATH` to compare the entire dictionaries directly against the pinned Williams source directory. Both parities matched in the direct comparison. The separate large-instance check verifies both optimal witnesses at 16 selected cutoffs, spanning the two parities and the three cut types at heights 216 and 257. These are stress tests, not the universal proof.

**Formalization status.** See the table above. The written uniform argument is complete but awaits independent review. In Lean, the only missing piece is `MidBound`. Its written proof uses the cut transfer (Lemma 4), Williams's Appendix B estimates for 3h < d < 200h, her extended Lemma 4 for longer distances, and `finite.cpp` for 16 ≤ h ≤ 215. None of these is formalized. `Bands.lean` checks only the rational arithmetic on her recorded bounds.

The local replay used Python 3.13.17, GCC 15.2.0 and Lean 4.36.0. The procedures are deterministic. The Lean axiom audits reported only `propext`, `Quot.sound`, and `Classical.choice`. The manifest hashes sources, certificates and the PDF.

**External certificate.** `williams-middle.json` is an unmodified copy of Ariel Williams’s `MIDDLE_CERTIFICATE.json` from the AW supplement, under CC BY 4.0. Its SHA-256 is pinned in `uniform.py`. To regenerate its original rational bounds independently, unpack `Exact_LM_Rulers_Support.zip` from the cited deposit and run `python independent_bounds.py` in `docs/research/sidon/evidence/lm_all_n_20261118/`. We ran that replay for both parities before applying the additional cut allowances. [Source and supplement](https://doi.org/10.5281/zenodo.24362078)

Aafi Khan Malek directed the project. OpenAI Codex assisted with literature search, mathematics, verification, software and writing. Anthropic's Claude (Claude Code) independently audited the argument against the original problem. It wrote the Lean assembly (`Uniform.lean`, `Problem4.lean`, `Sets.lean`, `generate_finite_base.py`), the Lean proof of the short-distance lemma (`Short.lean`), the repairs to `Spacing.lean` and the residual test `check_residual.py`.

### The finite base

`PackedRanges.lean` checks only the nearby holes at each end, and checks short batches of distances separately. `generate_packed_cases.py b b --block-size 32` emits the proof for one b, and `generate_finite_base.py` emits `FiniteBase.lean`. That file imports all 493 witness theorems for 4 ≤ b ≤ 496 and proves `finiteBase : ∀ b, 4 ≤ b → b ≤ 496 → Optima b (g0 b)` against the closed form `g0`. The previous separate pilot at b = 100 (`PackedPilot.lean`) is kept only as a regression test.
