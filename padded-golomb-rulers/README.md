# Exact thresholds for high-multiplicity Golomb rulers

Gupta and O’Bryant ask how tightly one can pack **g + b** integer marks on a ruler when any one distance may be measured by at most **g** pairs. The shortest conceivable length is **g + 2b − 2**. Their Problem 4 asks for the first **g** at which this length is possible, then asks what happens one step below it. [Original problem, §7, item 4](https://arxiv.org/abs/2605.14229)

**Result for every size.** For **b ≥ 2**, the threshold is the sum of the first **b** entries of **0, 1, 1, 2, 2, 2, 3, 3, 3, 3, …**, where each integer **j** occurs **j + 1** times. At **b = 1** the threshold is 1. For every **b ≥ 3**, reducing both the threshold and the number of marks by one leaves the minimum diameter unchanged. For example, 172 marks with cap 140 and 171 marks with cap 139 both have minimum length 202. [Paper (PDF)](paper/padded-rulers.pdf) · [LaTeX](paper/padded-rulers.tex) · [Uniform argument](paper/uniform.tex)

**How the proof covers infinitely many sizes.** The lower bound follows from counting consecutive gaps and the two ends. For the matching construction, cut a prefix of Williams’s gap schedule according to its parity and final run. At short distances the ends can be counted explicitly. At longer distances the cut can add only a bounded number of pairs near the join and the ends. Williams’s quantitative estimates absorb that change in every band at every height **h ≥ 216**. Exact enumeration handles the intervening heights. Avoiding the midpoints of nearby holes gives a mark whose removal proves the second optimum. The paper gives the bounds and all transitions between ranges.

**Prior work.** Akwei gives exact thresholds through 31 and one-below diameters through 12. The December 1 OEIS entry credits the lower bound and lists the all-size formula as a conjecture. A December 7, 2026 search of arXiv, DataCite and OEIS located no previous all-size solution. Our argument relies on Williams’s explicit AW schedules and her quantitative estimates for their distance counts. [Akwei](https://doi.org/10.5281/zenodo.24373974) · [OEIS revision](https://github.com/oeis/oeisdata/blob/cb8e17da1db254f290c44a12186e44dfb184986d/seq/A400/A400044.seq) · [Williams](https://doi.org/10.5281/zenodo.24362078)

## Reproduction

From this directory, on Linux with Python 3, a C++17 compiler and Lean 4.36.0:

```sh
python3 construct.py
sha256sum -c SHA256SUMS
python3 verify.py
g++ -O3 -std=c++17 finite.cpp -o /tmp/padded-rulers
/tmp/padded-rulers
python3 uniform.py
lean -M 1800 Ruler.lean
lean Transfer.lean
lean Cut.lean
lean Rows.lean
export LEAN_PATH="$(mktemp -d)"
lean -o "$LEAN_PATH/Foundations.olean" Foundations.lean
lean -o "$LEAN_PATH/Deletion.olean" Deletion.lean
lean -o "$LEAN_PATH/FiniteCore.olean" FiniteCore.lean
lean -M 2200 FiniteSmall.lean
lean -o "$LEAN_PATH/SparseCore.olean" SparseCore.lean
lean -o "$LEAN_PATH/SparseHistogram.olean" SparseHistogram.lean
lean -M 2200 FiniteSparse.lean
lean -o "$LEAN_PATH/PackedHistogram.olean" PackedHistogram.lean
python3 generate_packed_cases.py 41 60 | cmp PackedBatch.lean -
lean -M 2200 PackedBatch.lean
lean -M 2200 PackedPilot.lean
lean -M 2200 "$PWD/Bands.lean"
g++ -O3 -std=c++17 audit.cpp -o /tmp/golomb-audit
/tmp/golomb-audit
python3 audit_events.py
g++ -O3 -std=c++17 audit_large.cpp -o /tmp/golomb-audit-large
python3 audit_large_inputs.py | /tmp/golomb-audit-large
```

To construct the actual two optimal rulers for a chosen parameter, run `python3 witness.py 1000` with the desired positive integer. The output lists the holes in the interval from zero to the reported diameter. The complement is the set of marks. A null second list means the reduced cap would be zero.

| Evidence | What it establishes |
| --- | --- |
| Written proof | The universal construction, both lower bounds, the short-distance count, the transfer from full words to cut prefixes, the extension of Williams’s large-distance estimate and the midpoint deletion argument. This is a research manuscript awaiting independent mathematical review. |
| Certified computation | `verify.py` counts all distances on both rulers for every **4 ≤ b ≤ 512** by two methods. `finite.cpp` verifies both parities at all heights **16 through 215**, checking every prefix directly wherever a common upper bound is insufficient. |
| Exact rational arithmetic | `uniform.py` checks **3,152 bands and six exceptional lines** for all heights **h ≥ 216**. The smallest spare allowance at the cutoff is **2/151**. |
| Kernel-checked | `FiniteSmall.lean` proves both exact optima for each **4 ≤ b ≤ 32** with the Boolean-word predicate. The sparse checker in `FiniteSparse.lean` proves both exact optima for each **33 ≤ b ≤ 40**. The packed histogram checks **41 ≤ b ≤ 60** and an isolated test at **b = 100**. The smaller admissible cases are in `Deletion.lean`. |
| Other kernel-checked components | `Ruler.lean` checks the two actual rulers at **b = 32**. `Transfer.lean` verifies the long-distance arithmetic for unbounded heights and the two deletion-budget implications. `Foundations.lean` proves both lower bounds for every Boolean word, the closed-form arithmetic and the exact complement identity. `Deletion.lean` proves existence of a deletable mark under explicit packing and slack conditions and states both optimization conclusions. `Cut.lean` bounds the new pairs introduced by a cyclic cut. `Bands.lean` checks all 3,158 archived numerical inequalities in the kernel and proves their transfer to all heights. |

**Independent computational audit.** `audit.cpp` generates the four arithmetic progressions per row, counts by index lag, and rechecks disputed prefixes by translating circular coordinates. It verified 26,724,200 full-word distances and 5,504 prefix-distance checks. `audit_events.py` rederives the parametric events from row coordinates and compares their canonical digests. Use `--reference PATH` to compare the entire dictionaries directly against the pinned Williams source directory. Both parities matched in the direct comparison. The separate large-instance check verifies both optimal witnesses at 16 selected cutoffs, spanning the two parities and the three cut types at heights 216 and 257. These are stress tests, not the universal proof.

**Formalization status.** `thresholdLower` and `oneBelowLower` quantify over every placement and size. `optimaOfConstruction` takes explicit geometric and counting hypotheses on the constructed word. An unconditional Lean proof of its all-size existence hypotheses is outstanding, including the link from the actual schedule to the full-word bounds and the remaining finite witness cases. The manuscript presents a complete computer-assisted argument; human peer review is pending.

The local replay used Python 3.13.17, GCC 15.2.0 and Lean 4.36.0. The procedures are deterministic. The Lean axiom audits reported only `propext`, `Quot.sound`, and `Classical.choice`. The manifest hashes sources, certificates and the PDF.

**External certificate.** `williams-middle.json` is an unmodified copy of Ariel Williams’s `MIDDLE_CERTIFICATE.json` from the AW supplement, under CC BY 4.0. Its SHA-256 is pinned in `uniform.py`. To regenerate its original rational bounds independently, unpack `Exact_LM_Rulers_Support.zip` from the cited deposit and run `python independent_bounds.py` in `docs/research/sidon/evidence/lm_all_n_20261118/`. We ran that replay for both parities before applying the additional cut allowances. [Source and supplement](https://doi.org/10.5281/zenodo.24362078)

Aafi Khan Malek directed the project. OpenAI Codex assisted with literature search, mathematics, verification, software and writing.

### Checking the remaining finite base

The split checker in PackedRanges.lean checks only the nearby holes at
each end, and checks short batches of distances separately. For example,
to reproduce the large local test with an already compiled Lean build:

```sh
lean -o "$LEAN_PATH/PackedRanges.olean" PackedRanges.lean
python3 generate_packed_cases.py 496 496 --block-size 32 > /tmp/PaddedCase496.lean
lean --root=/tmp -DwarningAsError=true -M 2600 /tmp/PaddedCase496.lean
```

The dedicated finite-base workflow partitions 61 through 496 into
disjoint shards. Individual passing rows and the finite workflow do not
prove the uniform upper bounds above the finite base. The generic
translated-interval charging lemma is now kernel-checked in Rows.lean.

The local kernel replay also passed for every b from 61 through 99 and for b = 150 and b = 496. The previous committed pilot covers b = 100.
