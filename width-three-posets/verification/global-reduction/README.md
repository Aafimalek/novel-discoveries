# The global step: from one good pair to every width-three poset

**Not a proof of the 1/3–2/3 conjecture for width three.** The conjecture
remains open here. This directory asks which hypotheses of the block-propagation
theorem
[`exists_balanced_of_cut_certificates`](../weighted-block-propagation/README.md)
hold automatically for an arbitrary finite width-three poset, and which can fail.
It answers with Lean theorems and exhaustive exact censuses of small posets.

**Main finding.** The global statement `GlobalCertificateReduction` asks for a
good pair with `Pr(a<b) ≤ 2/3` whose cuts all carry Lean certificates. It holds
for every width-three poset with at most 9 elements. It **fails at 10 elements**:
exactly 9 of the 397221 non-chain width-three posets have no such pair. Two
independent programs compute this. For one of them,
[`Counterexample10.lean`](Counterexample10.lean) checks the static half in the
kernel. Every good pair either forks directly above `b`, which is never
certifiable by a kernel-checked theorem, or has `Pr(a<b) > 2/3` by 13 comparison
inequalities checked in Lean. In the 9 posets, every good pair
with `Pr(a<b) ≤ 2/3` has a fork directly above `b`. The certificate method
therefore needs a new argument at the bottom fork cut `{b}`. Each of the 9
posets has a balanced pair, and each dual has a certified pair.

Notation: `t` is the number of linear extensions, and `c(b)` is the number with
`a` before `b`, so `Pr(a<b) = c(b)/t`. A *good pair* `(a, b)` is incomparable, with
every `z < a` also below `b`. Its *branch* is `S = {z : b ≤ z, ¬ a < z}`. A *cut*
is a proper ideal `D` of `S` containing `b`. It is a *fork cut* if `S \ D` has two
minimal labels. Certificates are the Lean `SingleCertificate` and
`WeightedCertificate`.

## Evidence status

| Claim | Status |
|---|---|
| Every finite non-chain poset has downset twins, so a good pair with `2c(b) ≤ t` exists | Kernel-checked (`exists_downset_twins`, `exists_good_pair_half`) |
| Width ≤ 3: two labels dominate every branch, so the `maxima` hypothesis is automatic | Kernel-checked (`branch_maxima_of_width_three`) |
| `half` can be weakened to `3c(b) ≤ 2t` | Kernel-checked (`exists_balanced_of_cut_certificates_weak`, `exists_balanced_of_width_three`) |
| Chain branch ⇒ every cut has a single certificate ⇒ a balanced branch label (no width hypothesis) | Kernel-checked (`singleCertificate_of_chain_branch`, `exists_balanced_of_chain_branch`) |
| Width ≤ 3: for any `a, b`, the branch of `(a,b)` or of `(b,a)` is a chain | Kernel-checked (`branch_chain_or_branch_chain`) |
| Width ≤ 3, twins: some label is balanced, or one orientation is low (`3c < t`) and the other has a chain branch | Kernel-checked (`twin_balanced_or_low`) |
| Width ≤ 3: a cut whose complement has a least label has a single certificate, so only fork cuts need a hypothesis | Kernel-checked (`singleCertificate_of_least_outside`, `certificates_of_fork_certificates`, `exists_balanced_of_fork_certificates`, `certifiedGoodPair_iff_fork`) |
| The fork cut `{b}` never has a certificate, so a certified pair has no fork directly above `b` | Kernel-checked (`not_cutCertificate_bottom_fork`, `no_bottom_fork_of_certifiedGoodPair`) |
| `GlobalCertificateReduction` ⇒ width-three conjecture; with a "some pair is balanced" escape clause the statement is *equivalent* to the conjecture | Kernel-checked (`widthThreeConjecture_of_reduction`, `reductionOrBalanced_iff`) |
| `GlobalCertificateReduction` holds for every width-three poset with ≤ 9 elements | Computation (`census3.py`, [log](census3-9.log); also `census.py`, [log](census-9.log)) |
| `GlobalCertificateReduction` **fails** for exactly 9 of the 397221 non-chain width-three posets with 10 elements; in each, every good pair with `3c(b) ≤ 2t` forks directly above `b` | Computation, two independent programs (`census3.py`, [log](census3-10.log); `census-chain.py`, [log](census-chain-10.log); `independent.py`, [log](independent-nochain-10.log)) |
| For one of them (`t = 637`): width ≤ 3, not a chain, and every good pair forks directly above `b` or lies in an explicit list of 13 pairs; if those 13 pairs have `Pr(a<b) > 2/3`, it has no certified pair and `¬ GlobalCertificateReduction` | Kernel-checked (`Counterexample.good_split`, `no_certifiedGoodPair`, `not_globalCertificateReduction_of_high`) |
| Those 13 pairs do have `Pr(a<b) > 2/3` | Kernel-checked (`Counterexample.high`) and two exact computations (`counterexample10.py`, [log](counterexample10.log)) |
| The 9 posets all have balanced pairs, and their duals all have certified pairs | Computation (`independent.py`, [log](independent-nochain-10.log), [dual log](independent-nochain-10-dual.log)) |
| `independent.py` and `hypotheses.py` agree on `t`, every `c(a,b)` and every certificate verdict for all 1601 non-chain posets with ≤ 7 elements (14833 good pairs) | Computation (`crosscheck.py`, [log](crosscheck-7.log)) |
| Restricting the pair to downset twins fails, first at 6 elements | Computation (`census2.py`, [log](census2-9.log)); exact example below |
| A good pair with `3c(b) ≤ 2t` and a **chain** branch exists for every poset with ≤ 8 elements; it fails for exactly 3 of the 53107 posets with 9 elements and 55 of the 397221 with 10 | Computation (`census-chain.py`, [log](census-chain-9.log); `census3.py`); examples below ([log](chain-counterexamples.log)) |
| "No fork directly above `b`" does not imply certification (good pairs of posets and duals, no probability condition: 2 pairs at 8 elements, 60 at 9) | Computation (`fork-census.py`, [log](fork-census-9.log)) |
| The general rank-pooling LP certifies no cut that the Lean certificates miss (≤ 8 elements) | Computation (`lp-compare.py`, [log](lp-compare-8.log)) |
| Hill-climbing (primal and dual pairs together) up to 20 elements found no poset without a certified pair | Computation, inconclusive search (`climb.py`, logs `climb-*.log`); the exhaustive count at 10 elements supersedes it for the primal statement |

## The global statements

```lean
def CertifiedGoodPair P a b :=          -- hypotheses of the weak theorem
  ¬ b ≤ a ∧ ¬ a < b ∧ (∀ z, z < a → z < b) ∧ 3 c(b) ≤ 2 t ∧
  ∀ D, BranchIdeal a b D → b ∈ D → (∃ z ∈ branch, z ∉ D) → CutCertificate a b D

def GlobalCertificateReduction :=       -- false at 10 elements (computed; see below)
  ∀ P, WidthAtMostThree P → NotChain P → ∃ a b, CertifiedGoodPair P a b
```

`widthThreeConjecture_of_reduction` proves that `GlobalCertificateReduction`
implies the width-three conjecture. `certifiedGoodPair_iff_fork` shows that, in
width three, the certificate clause may be restricted to fork cuts. Thus the open
global step asks for one good pair with `3c(b) ≤ 2t` whose fork cuts all have
certificates. By `no_bottom_fork_of_certifiedGoodPair`, such a pair can have no
fork directly above `b`. An escape clause such as "or some pair is balanced"
would make the statement equivalent to the conjecture (`reductionOrBalanced_iff`),
so it would not be a reduction.

At 10 elements the statement fails. The obstruction is always the bottom fork. In
the 9 failing posets, every good pair with `3c(b) ≤ 2t` has two minimal labels in
`S \ {b}`, and every good pair without that fork has `Pr(a<b) > 2/3`. A corrected
global reduction must either certify the cut `{b}` under a bottom fork, which needs
information about `p = Pr(a<b)` such as the fork/diamond bound `p ≤ 5/18` and
cannot come from static certificates, or allow the dual poset. The dual repairs
all 9 failures. `DualReduction.lean` now checks that linear extensions correspond
under rank reversal and that a balanced pair of the dual is balanced in the
original after reversing its order. The checked theorem
`widthThreeConjecture_of_dualReduction` derives the width-three conjecture
from `DualCertificateReduction`. The latter quantifies over non-chain
width-at-most-three posets and requires a certified good pair in the poset
or its dual. This hypothesis remains open. The strict audit is in
`codex-dual-reduction-audit.log`.

## Cuts with a greatest element

The strict Lean theorem `cutCertificate_iff_of_top` applies to a branch
ideal `D` containing `b` with greatest element `u ≠ b`. It characterizes
`CutCertificate a b D` by either one outside head with outside gate size
at most `D.card`, or two distinct outside heads with nonnegative integer
weights of positive sum satisfying the two outside-gate inequalities.
The direction from a certificate to this test and its converse are both
proved. See `ForkCuts.lean` and the nine audits in `codex-fork-cuts-audit.log`.

## Censuses

### Faster canonical class generation

The C++ generator follows maximal-element augmentation. An ideal gives the
predecessors of the new maximal element. The ideal's complement must contain
no antichain of size three, since exactly those elements are incomparable
to the new element. The generator reduces each extension to a canonical form
using color refinement and individualization. It skips indistinguishable
choices only when the two vertices have identical strict upsets and
downsets, so their transposition is an automorphism. It stores every
distinct canonical row at each level.

The independent Python generator agreed on the full sets of labeled
canonical forms through seven elements. The revised two-way ideal dynamic
program agreed with the earlier dynamic program on every comparison count
for those classes and their duals, 3,216 inputs in all. See
`codex-generator-control.log`. The class stream itself carries no
certificate verdicts. The exact Python checker evaluates each class by
the same chain- and fork-certificate rules above.

```sh
g++ -std=c++20 -O2 -Wall -Wextra -Werror generate-width-three.cpp -o /tmp/generate-width-three
/tmp/generate-width-three 1 10 > /tmp/width-three-10.classes
python3 census-dual.py 10 --classes /tmp/width-three-10.classes --dump /tmp/width-three-10.failures.json
```

The full run through ten reproduced 397,222 isomorphism classes of size ten,
397,221 of them non-chain. Their primal verdicts were 397,166 chain witnesses,
46 fork witnesses, and nine failures. The separate exhaustive linear-extension
checker confirmed that all nine duals have certified pairs. Thus every
non-chain width-at-most-three poset through size ten passes the dual-closed
test in the exact census. The input hashes, outputs, and independent
comparisons are in `codex-census-10.log`.

```sh
python3 crosscheck-dual.py 1 codex-census-10.log
```

At size eleven the generator produced 3,195,182 canonical classes, including
the chain. The stream SHA-256 is
`201f1cf88cafba816e3a67e859c739efe4abe4b9ecc6ebd9e0b15de83b805bbe`.
`codex-census-11-generation.log` records the class stream. For an independent
pure Python verdict replay, run:

```sh
/tmp/generate-width-three 11 11 > /tmp/width-three-11.classes
python3 census-dual.py 11 11 --classes /tmp/width-three-11.classes --dump /tmp/width-three-11.failures.json
```

The `--filter-chain` mode performs an exact fast test before the Python
certificate check. It enumerates the legal minimal-element choices on each
remaining-label mask. To count extensions with `a` before `b`, it adds
`a` as a prerequisite for choosing `b`. The returned count is exact
because each legal extension follows one path to the empty mask and the
extra prerequisite removes precisely the extensions with `b` first.
Counts are at most `11!`, so the threshold calculation is within
32-bit unsigned range. The filter drops a non-chain class only when it
finds a good pair with a chain branch and `3*c(a,b) <= 2*t`.

The independent full Python size-ten run agrees with the combined native
chain filter and Python residual run. The filter accepted 397,166 classes
by a chain witness. The 55 residual rows gave the same 46 fork witnesses
and nine independently verified dual repairs. See
`codex-chain-filter-audit.log`.

```sh
/tmp/generate-width-three --filter-chain < /tmp/width-three-11.classes > /tmp/width-three-11.residual
python3 census-dual.py 11 11 --classes /tmp/width-three-11.residual --dump /tmp/width-three-11.failures.json
```

**Size-eleven verdict.** The exact native filter checked a chain witness on
3,194,327 of the 3,195,181 non-chain classes. The Python checker for the
854 remaining classes found 655 fork witnesses and 199 primal failures.
Each of the 199 duals has a certified pair. The separate brute-force
linear-extension checker confirmed every one of those failures and dual
repairs. This gives a positive dual-closed census through eleven elements.
It leaves the unrestricted `DualCertificateReduction` open.

The full inputs and results are described in `codex-census-11.log`. The
854 residual rows are retained in `codex-census-11-residual.txt`, and
`codex-census-11-failures.json` records the 199 labeled pairs of a poset
and its dual. A second checker also independently enumerated the linear
extensions of every one of the 854 residual classes and reproduced their
primal verdicts. Replay the two checks with:

```sh
python3 census-dual.py 11 11 --classes codex-census-11-residual.txt
python3 crosscheck-dual.py 1 codex-census-11.log
python3 check-census11-residual.py
```

All posets of width at most three with at most nine elements, up to isomorphism,
are generated by `posets.py` with exact canonical forms. The counts are 1, 2, 5,
15, 55, 245, 1285, 7790, and 53108, including one chain at each size. Through 7
elements, they match a brute-force filter. Linear-extension counts are exact
integer dynamic programming over ideals (`hypotheses.py`), cross-checked against
brute force for `n ≤ 6` ([selftest](selftest.log)).

Through `n = 9`, `census3.py` checks every good pair with `3c(b) ≤ 2t`. It
asserts both kernel-checked facts on the data: every least-outside cut is
certified, and no pair with a bottom fork is certified.

| n | posets | with certified pair | with chain pair | weak good pairs | chain | bottom fork | certified |
|---|---:|---:|---:|---:|---:|---:|---:|
| 6 | 244 | 244 | 244 | 1307 | 1198 | 95 | 1212 |
| 7 | 1284 | 1284 | 1284 | 7722 | 6803 | 775 | 6947 |
| 8 | 7789 | 7789 | 7789 | 50954 | 43238 | 6372 | 44581 |
| 9 | 53107 | 53107 | 53104 | 370796 | 304492 | 54005 | 316761 |
| 10 | 397221 | **397212** | 397166 | 2913294 | 2326889 | 473025 | 2439708 |

### No certified pair at ten elements

The 9 failing posets, with their good pairs satisfying `3c(b) ≤ 2t`, are listed
below. Every listed pair forks directly above `b`
([independent log](independent-nochain-10.log)).

| down | t | weak good pairs, `Pr(a<b)` |
|---|---:|---|
| `[0,0,1,2,2,18,26,23,51,379]` | 956 | (0,1) 72/239, (0,4) 585/956, (3,4) 78/239 |
| `[0,0,1,2,2,18,26,23,51,383]` | 907 | (0,1) 279/907, (0,4) 564/907, (3,4) 295/907 |
| `[0,0,1,2,2,18,50,26,23,447]` | 950 | (0,1) 6/19, (0,4) 12/19, (3,4) 157/475 |
| `[0,0,2,2,3,10,14,27,43,367]` | 905 | (0,1) 237/905, (0,3) 534/905, (2,3) 297/905 |
| `[0,0,2,2,10,11,14,26,79,158]` | 1098 | (0,1) 193/1098, (0,2) 98/183, (0,3) 223/549, (2,3) 355/1098 |
| `[0,0,2,2,10,11,14,27,59,223]` | 686 | (0,1) 151/686, (0,3) 171/343, (2,3) 201/686, (2,4) 435/686 |
| `[0,0,2,2,10,14,11,26,91,155]` | 1170 | (0,1) 27/130, (0,3) 6/13, (2,3) 16/65, (2,4) 69/130 |
| `[0,0,2,2,10,14,11,26,91,158]` | 1110 | (0,1) 223/1110, (0,2) 71/111, (0,3) 50/111, (2,3) 59/222, (2,4) 127/222 |
| `[0,0,2,2,10,14,11,27,91,255]` | 637 | (0,1) 142/637, (0,3) 321/637, (2,3) 184/637, (2,4) 401/637 |

Several of these pairs are balanced. For example, `Pr(0<3) = 321/637` in the last
poset. The certificate hypothesis still fails at `{b}`, so
`exists_balanced_of_cut_certificates` cannot be applied. Balance must be read off
directly.

[`Counterexample10.lean`](Counterexample10.lean) treats the last poset, on
`Fin 10` with covering chains `1<3<4<7<9`, `0<6<8`, `2<5`. By `decide +kernel`,
`good_split` shows that every good pair either has two distinct minimal labels in
`S \ {b}` or is one of the 13 pairs `(0,2) (0,4) (0,5) (1,0) (2,6) (2,7) (2,8)
(3,2) (4,5) (4,6) (6,7) (7,8) (8,9)`. `no_certifiedGoodPair` and
`not_globalCertificateReduction_of_high` then follow from
`no_bottom_fork_of_certifiedGoodPair`. Their one hypothesis, `high`, says that
`2t < 3c(a,b)` for those 13 pairs. [counterexample10.py](counterexample10.py)
checks it exactly, with `t = 637` and the smallest probabilities `431/637`,
`9/13` and `453/637`, by ideal dynamic programming and by enumerating all 637
linear extensions ([log](counterexample10.log)). The verified Lean enumerator checks `t = 637` and all 13 inequalities.
The unconditional theorem `Counterexample.not_globalCertificateReduction`
refutes the primal reduction. `Counterexample.hasBalancedPair` proves
balance for this example using the exact count `321`. The strict build and
all five target module audits are in `codex-counterexample10-audit.log`.
`Counterexample.listed_counts` computes the thirteen exact values, in the
order in `nofork`. The pointwise theorem `jcc_eq` identifies them with the
ranking counts. Both pass the fresh audit in `codex-thirteen-counts-audit.log`.

### Twin restriction fails at six elements

Take `down = [0,0,2,2,10,11]`, with covers `1<2`, `1<3`, `3<4`, `0<5`, `3<5`; here
`t = 33`. The twin pairs are `{0,1}` and `{2,3}`:

* `Pr(0<1) = 8/33` is low, but the branch `{1,2,3,4}` forks directly above `1`
  (`2, 3`), so the cut `{1}` is uncertified. The reverse has `Pr(1<0) = 25/33 > 2/3`.
* `Pr(2<3) = 3/11` is low, but the branch `{3,4,5}` forks above `3`. The reverse
  has `Pr(3<2) = 8/11 > 2/3`.

The non-twin pair `(0,3)` has a chain branch `{3,4}` and `Pr(0<3) = 6/11`.

### No chain pair at nine elements

`chain-counterexamples.py` ([log](chain-counterexamples.log)) prints every good
pair of the three posets. In each case, the weak good pairs with chain branches
are missing, and the only certified weak pair is the minimal twin pair `(0,1)`.
Its branch is a chain `1 < 3` (or `1 < 2`) followed by a fork. At that fork cut a
single certificate works, because the chain gives enough anchor credit.

| down | t | certified pair | Pr(0<1) | its branch |
|---|---:|---|---:|---|
| `[0,0,1,2,10,10,43,47,123]` | 194 | (0,1) | 31/97 | `1<3<{4,5}` |
| `[0,0,2,3,6,6,39,47,119]` | 183 | (0,1) | 17/61 | `1<2<{4,5}` |
| `[0,0,2,6,3,6,39,55,127]` | 169 | (0,1) | 48/169 | `1<2<{3,5}` |

Thus the chain-branch theorem alone, which needs no certificate hypothesis, does
not give the global step. These are exact counterexamples to that shortcut, not to
the conjecture: each poset has balanced pairs, which are listed in the log. Each
dual poset still has a chain pair.

## Lean replay

`GlobalReduction.lean` imports the modules of `weighted-block-propagation` up to
`CutPropagation`. `Counterexample10.lean` imports `GlobalReduction`. The runner
extracts the pinned archive, checks every prerequisite SHA-256, builds the
prerequisites, and builds both new modules with `-DwarningAsError=true`. It
requires the listed axiom audits and only `propext`, `Classical.choice`, and
`Quot.sound` ([build log](lean-audit.log), Lean 4.36.0 `611c117b`, Mathlib
`fc4f59e5`, Windows 11). There is no `sorry`, `axiom`, or `native_decide`.

```sh
python check-lean.py NEW_BUILD_DIR --lean LEAN_BIN --lean-path "<Mathlib fc4f59e lib dirs; Lean lib>" \
  --mathlib MATHLIB_CHECKOUT --memory 2450
python census3.py 9 > census3-9.log          # ~4 min
python census3.py 10 10 > census3-10.log     # ~27 min
python census-chain.py 9 > census-chain-9.log
python census-chain.py 10 10 > census-chain-10.log
python independent.py nochain-10.json > independent-nochain-10.log
python independent.py nochain-10.json --dual > independent-nochain-10-dual.log
python counterexample10.py > counterexample10.log
python crosscheck.py 7 > crosscheck-7.log
python chain-counterexamples.py > chain-counterexamples.log
```

## What remains open

1. **A corrected global step.** `GlobalCertificateReduction` is false at 10
   elements, by computation. It is kernel-checked modulo 13 computed counts. A proof
   of any corrected version would also have to choose the pair; twins fail at six
   elements and chain pairs at nine. Two repairs remain untested beyond what is
   recorded here:
   (a) allow the dual poset. This repairs all 9 failures at 10 elements, but the
   census of the primal-or-dual statement beyond 9 elements has not been run, and
   duality is not formalized in Lean.
   (b) add a non-static rule at the bottom fork cut `{b}`, for example the
   fork/diamond bound of the [main note](../../README.md), which needs `p ≤ 5/18`.
   No general bottom-fork theorem is known.
2. **Fork cuts above the bottom.** Every such cut needs a single or weighted
   certificate. No symbolic condition for arbitrary width-three branches is known.
3. **The `high` counts in Lean.** The 13 inequalities behind
   `not_globalCertificateReduction_of_high` are computed, not kernel-checked.
   Proving them would require a verified count of linear extensions, for example
   a verified ideal dynamic program.

### Single deletions of the size-eleven primal failures

Among the 199 recorded size-eleven primal failures, 67 have a one-vertex
deletion isomorphic to a size-ten primal failure and 132 have zero such
deletions. Across all 2,189 deletions, 79 have that property. Deleting a
minimal label works for 13 of the 199 posets, and deleting a maximal
label works for 50. These are counts over the pinned census rows.
Canonical forms and a separate search for a relation-preserving
bijection agree on every deletion.

```sh
python3 -B audit-census11-deletions.py
```

See `codex-census-11-deletions.log` for hashes and the exact result.

### Local extension certificates for the dual witnesses

Let `P` be a finite poset of width at most three and let `a,b` be
incomparable. Assume every strict predecessor of `a` is a strict
predecessor of `b`, and the branch `{z : b ≤ z, not a < z}` is a chain.
Choose a set `T` of auxiliary labels disjoint from `{a,b}`. Write
`Q = P \ {a,b}`, and partition its linear extensions by their restriction
to `Q \ T`. This partitions the full extensions of `P` as well.

For an extension `w` of `Q`, number its gaps from zero (before the first
label) through `|Q|` (after the last). An allowed insertion gap for `a`
lies at or after its last predecessor and before its first successor.
Use `A = [l_a,r_a]` and `B = [l_b,r_b]` for the two resulting inclusive
integer intervals, using the initial or final gap if the corresponding
predecessor or successor set is empty. They are nonempty by transitivity.
Since `a,b` are incomparable, a choice `i ∈ A, j ∈ B` yields one extension
with `a<b` if `i≤j` and one with `b<a` if `j≤i`. A shared gap gives both
orders. Deleting the two labels recovers the gaps and the reduced order,
so this counts each full extension exactly once. The two contributions
from `w` are therefore

```text
AB(w) = Σ_(i∈A) max(0, r_b - max(i,l_b) + 1)
BA(w) = Σ_(i∈A) max(0, min(i,r_b) - l_b + 1).
```

If `Σ_w (2 BA(w) - AB(w)) ≥ 0` in each part, summing over the partition
gives `3 c(a,b) ≤ 2 t`. The existing chain-branch criterion then
makes `(a,b)` a certified good pair. This is a written sufficient
condition. Increasing the auxiliary set can only merge parts and
preserve their nonnegative margins.

When the two strict predecessor sets coincide, the gap intervals have
a common start `l`. The test for one reduced order simplifies to
`2 max(0,r_b-r_a) ≤ r_a-l+2`. Indeed, if `r_b ≤ r_a`, the two formulas
give `AB ≤ BA`. Otherwise let `m = |A|` and `n = |B|`. Then
`AB = m(2n-m+1)/2` and `BA = m(m+1)/2`, so the displayed inequality
is equivalent to `AB ≤ 2 BA`.

`find-gap-certificates.py` searches by auxiliary-set size and computes
the margins using reduced orders and the insertion formula.
`check-gap-certificates.py` independently enumerates full linear
extensions, assigns each extension to its restricted order and adds
either `-1` or `2` directly. It checks the relation to the primal via
canonicalization of its transpose, the incomparable good-pair and
chain-branch conditions, the number of parts and the exact least
margin. The certificate and counts concern the pinned primal-failure
rows only. The unrestricted dual reduction remains open.

| Size | No auxiliary label | One label | Two labels | Three labels | Total |
|---|---:|---:|---:|---:|---:|
| 10 | 4 | 2 | 3 | 0 | 9 |
| 11 | 65 | 97 | 35 | 2 | 199 |

The search finds the least auxiliary-set size over all good chain-branch
pairs in each dual. Every selected certificate passed the independent
checker. Input, source and output hashes are in
[`codex-gap-certificates.log`](codex-gap-certificates.log).

```sh
python3 -B find-gap-certificates.py WORK/gap-certificates.json
cmp gap-certificates.json WORK/gap-certificates.json
python3 -B check-gap-certificates.py WORK/gap-certificates.json
```

The [disjoint-chain auxiliary obstruction](unbounded-auxiliary.md)
shows that the number of required auxiliary labels is unbounded
over width-three posets, even with a choice of primal or dual.
It gives an exact minimum for the two-chain analogue.
