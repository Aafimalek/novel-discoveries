# Block propagation through every cut of the branch

**Kernel-checked propagation theorem with explicit hypotheses, a symbolic
Lean proof that the written scalar block condition yields a cut certificate at
every rail cut, and kernel-checked instances. Not a proof of the 1/3–2/3
conjecture for width three.** This connects the
[weighted-anchor bridge](../weighted-low-anchors/README.md) to a complete
propagation argument through the exclusive branch. The head gate bounds, the
final cut, the passage from cuts to a balanced label, and the passage from the
written block condition `AB ≤ s(A+B)` to cut certificates are now Lean lemmas.
Before, they were written arguments.

## Evidence status

| Claim | Status |
|---|---|
| Static head gate bounds `C`, `C+A`, `C+B` (in general form) | Kernel-checked (`GateBounds.lean`) |
| Exact two-anchor credit `min(d_u,d_v)+\|D(u)∪D(v)\|` as a rank lower bound | Kernel-checked (`anchorSum_ge`) |
| Final cut `t ≤ c(m₁)+c(m₂)+c(b)` | Kernel-checked (`ranking_card_le_final_cut`) |
| Propagation through all ideals ⇒ balanced label | Kernel-checked (`exists_balanced_of_cut_certificates`) |
| Two-rail branch: only `(\|X\|+1)(\|Y\|+1)` prefix cuts need certificates | Kernel-checked (`exists_balanced_of_rail_certificates`) |
| `Pr(a<b) ≤ 1/2` for isolated `a` and minimal `b` | Kernel-checked (`half_of_isolated`) |
| 77-cut whole-branch example: some branch label is balanced | Kernel-checked (`wholeBranch_balanced`). Certificates come from an untrusted generator and are re-checked by `decide +kernel` |
| Every proper ideal of the example has a certificate (100 ideals) | Computation (`replay-cuts.py`), independently subsumed by the kernel check over all 155 proper rail cuts |
| One cut: gate bounds `C, C+A, C+B`, anchor credit `≥ C+s` and `AB ≤ s(A+B)` ⇒ `CutCertificate` | Kernel-checked, symbolic (`cutCertificate_of_scalar`) |
| Rail identification: `\|earlierGate x y\| = \|D\|+1`, `\|pooledUpper x\| = \|D\|+1+A`, `A = u−J` (first cross-successor) | Kernel-checked (`earlierGate_eq_insert`, `card_pooledUpper_eq`, `gateInc_eq_firstSucc`) |
| Two-rail branch: scalar condition at incomparable-head cuts ⇒ certificate at every cut ⇒ balanced label | Kernel-checked, symbolic (`railCut_certificate_of_scalar`, `exists_balanced_of_rail_scalar`) |
| The written condition of [ordinal-block-credit.md](../lean-ordinal-prefix-credit/ordinal-block-credit.md) (`s = H−1+max(min(i,j),\|i−j\|)`, or `Γ−H−1` at `i=j=0`) on an arbitrary ordinal sequence of two-rail blocks ⇒ balanced label | Kernel-checked, symbolic (`scalar_of_written`, `exists_balanced_of_written_blocks`) |
| Offset-eight double-layer branch of the written note (25 labels): some branch label is balanced | Kernel-checked (`wholeBranch_balanced_written`). `decide +kernel` checks the written condition at its 81 incomparable cuts (`written_table`); no certificate is computed |
| The same 81 cuts satisfy the written condition | Computation (`replay-written.py`, [log](replay-written.log)), independent of Lean |
| The scalar condition does **not** cover the 77-cut example: it fails at exactly 1 of the 77 incomparable ideal cuts (the separating cut) | Computation (`scalar-vs-weighted.py`, [log](scalar-vs-weighted.log)) |
| The example poset has width exactly three | Written observation (isolated `a` plus a two-rail branch); not used by any theorem |

All Lean results use Lean 4.36.0 (commit `611c117b…`) and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Every module builds with
`-DwarningAsError=true`. Each audited theorem depends only on `propext`,
`Classical.choice`, and `Quot.sound`. There is no `sorry`, `axiom`,
`native_decide`, or `implemented_by`. See the [build log](lean-audit.log),
which records 29 axiom audits.

## Setting and hypotheses

`P` is a finite partial order and `Ranking P n` is the existing type of
strictly monotone injections `P → Fin n`. For `n = Fintype.card P` these are
exactly the linear extensions. For other `n` the statements still hold, but
they do not count linear extensions. Write `t = Nat.card (Ranking P n)` and
`c z = jointComparisonCount a z`, the number of rankings with `a` before `z`.
A label is *low* if `3c < t`, *high* if `2t < 3c`, and *balanced* otherwise.
Positions are one-based positions inside `Branch a b = {z | b ≤ z ∧ ¬ a < z}`.

Static sets, which use no rankings:

* `pooledLower a b u = {z ∈ branch | z ≤ u}` (inclusive downset);
* `pooledUpper a b x = {z ∈ branch | ¬ x < z}` (the gate of `x`);
* `earlierGate a b x y = {z ∈ branch | ¬ x < z ∧ ¬ y ≤ z}`;
* `unionSize u v = |D(u) ∪ D(v)|`, `deficit u v = unionSize u v - |D(u)|`.

## Lean statements

**Gate bounds** (`GateBounds.lean`). For every ranking `R`:

* `branchPosition_le_gate`: `pos x ≤ |pooledUpper x|`;
* `branchPosition_le_earlierGate`: if `R.rank x < R.rank y` then
  `pos x ≤ |earlierGate x y|`;
* `anchorSum_ge`: `min |D(u)| |D(v)| + |D(u) ∪ D(v)| ≤ pos u + pos v`,
  for any labels, equal or not;
* `weightedHeads_of_gates` (`x ≠ y`): `p·pos x + q·pos y` is at most
  `p·|earlierGate x y| + q·|pooledUpper y|` or
  `p·|pooledUpper x| + q·|earlierGate y x|`.

In an ordinal two-rail block with heads `x_i, y_j`, the earlier gate has
`C = H+i+j+1` labels and the two gates have `C+A` and `C+B` labels. These are
the written head bounds. The static sets never exceed those counts, so the
Lean form is at least as strong. At the separating cut of the example,
`replay-cuts.py` asserts gates `(8, 8)` and uppers `(16, 17)`, so `C=8`,
`A=8`, and `B=9`.

**Cut certificates** (`CutPropagation.lean`). Let `D` be a finite set of
labels.

* `SingleCertificate a b D`: there are `x ∉ D` in the branch and
  `u, v ∈ D` with `|pooledUpper x| ≤ min |D(u)| |D(v)| + unionSize u v`.
* `WeightedCertificate a b D`: there are distinct branch labels
  `x, y ∉ D`, anchors `u, v ∈ D`, and weights `p + q > 0`. With
  `α = deficit u v`, `β = deficit v u`, `U = unionSize u v`, require `α + β > 0`
  and, for both head orders,

      (α+β)·(p·|earlierGate x y| + q·|pooledUpper y|) + 2(p+q)αβ ≤ 2(p+q)(α+β)U
      (α+β)·(p·|pooledUpper x| + q·|earlierGate y x|) + 2(p+q)αβ ≤ 2(p+q)(α+β)U.

  With the transposed weights `(p,q) = (B,A)` this is the bridge's
  `H ≤ 2M` test at that cut.
* `CutCertificate = SingleCertificate ∨ WeightedCertificate`.

`single_certificate_false` and `weighted_certificate_false` derive `False`
from a certificate whose heads are high and anchors are low. The first uses
the earlier equal-weight joint pooling with a repeated head. The second uses
`weightedAnchorRanks_of_downsets` and `weightedRankingGap_impossible` from the
bridge.

**Main theorem** `exists_balanced_of_cut_certificates`:

    (hba : ¬ b ≤ a) (hab : ¬ a < b) (hd : ∀ z, z < a → z < b)
    (half : 2 * c b ≤ t)
    (hm₁ : Branch a b m₁) (hm₂ : Branch a b m₂)
    (maxima : ∀ z, Branch a b z → z ≤ m₁ ∨ z ≤ m₂)
    (certificates : ∀ D, BranchIdeal a b D → b ∈ D →
        (∃ z, Branch a b z ∧ z ∉ D) → CutCertificate a b D) :
    ∃ z, Branch a b z ∧ t ≤ 3 * c z ∧ 3 * c z ≤ 2 * t

The proof is a short argument by contradiction. Under no balance, the low
branch labels form a branch ideal `D` containing `b`, because counts are
monotone (`comparisonCount_mono`) and `half` holds. If `D` is proper, its
certificate has high heads and low anchors, which is a contradiction. If `D`
is the whole branch, `ranking_card_le_final_cut` gives
`t ≤ c m₁ + c m₂ + c b < t`. That lemma uses the existing swap injection
(`natCard_bin_succ_le`) to bound `Pr(S < a)` by `Pr(a < b)`. This covers the
initial chain, one-head and comparable-head, empty-rail, and final steps of the
written proof, with no separate case analysis: each is a certificate at some
cut.

**Two rails** (`TwoRailPropagation.lean`). If the branch is covered by two
lists `X, Y`, each `Pairwise (· < ·)`, with all their entries in the branch,
then every branch ideal is a `railCut X Y i j`, the union of a prefix of each
rail (`branchIdeal_eq_railCut`). Thus `exists_balanced_of_rail_certificates`
needs certificates only for `i ≤ |X|`, `j ≤ |Y|`. An ordinal sequence of
two-rail blocks after an initial chain is such a cover. Concatenate the chain
and the left rails into `X` and the right rails into `Y`; arbitrary cross
relations inside blocks are allowed.

**Isolated label** (`IsolatedHalf.lean`). `half_of_isolated` gives
`2 * c b ≤ t` when `a` is comparable to nothing and `b` is minimal. It
swaps the ranks of `a` and `b`.

## Symbolic block lemma (`ScalarBlock.lean`, `OrdinalBlocks.lean`)

These modules close open item 1 of the previous version. Certificates are no
longer checked cut by cut. A theorem produces them.

**One cut.** `cutCertificate_of_scalar`: let `D` be a branch ideal, `x ≠ y`
branch labels outside `D`, `u, v ∈ D`, and `C, A, B, s` natural numbers with

    2 ≤ C,
    |earlierGate x y| ≤ C,  |earlierGate y x| ≤ C,
    |pooledUpper x| ≤ C + A,  |pooledUpper y| ≤ C + B,
    C + s ≤ anchorCredit u v = min |D(u)| |D(v)| + |D(u) ∪ D(v)|,
    A * B ≤ s * (A + B).

Then `CutCertificate a b D`. If `A = 0` or `B = 0`, it is a single-head
certificate. Otherwise it is the weighted certificate with head weights
`(B, A)`. The arithmetic step is `weighted_budget_of_max`. The clipped budget
`2M = 2U − 2αβ/(α+β)` dominates the unclipped credit `2U − max(α,β)`, because
`2αβ ≤ (α+β)max(α,β)`. If `D(u) = D(v)` (repeated anchor), the proof pairs `u`
with a strictly smaller label of `D`, which gives deficits `(α', 0)`. Such a
label exists because `C ≥ 2` and `s ≥ 1` force `|D(u)| ≥ 2`.

**Rails.** Let `X, Y` be disjoint strictly increasing lists covering the
branch, `D = railCut X Y I J` an ideal, and `x = X[I]`, `y = Y[J]` the heads.
Put `gateInc x L = |{z ∈ L : ¬ x < z}|`, `A = gateInc x (Y.drop J)` and
`B = gateInc y (X.drop I)`.

* `earlierGate_eq_insert`: for incomparable heads,
  `earlierGate x y = insert x D`, so `|earlierGate x y| = |D| + 1 = C`.
* `card_pooledUpper_eq`: `|pooledUpper x| = |D| + 1 + A = C + A`.
* `gateInc_eq_firstSucc`: let `u ≥ J` be the first index whose label is a
  strict successor of `x`, or `u = |Y|` if there is none. Then `A = u − J`,
  the written gate increment `u_i − j`.
* `exists_railCut_anchors`: the last labels of the two prefixes have credit
  `≥ |D| + 1`. A label is repeated if one prefix is empty. This gives
  single-head certificates when a rail is exhausted or the heads are
  comparable.
* `railCut_certificate_of_scalar`: every proper rail cut that is an ideal
  containing `b` has a certificate under one condition. Whenever both heads
  exist and are incomparable, some `u, v ∈ D` and `s` must satisfy
  `|D| + 1 + s ≤ anchorCredit u v` and `A * B ≤ s * (A + B)`.
* `exists_balanced_of_rail_scalar` adds the good-pair hypotheses. It is
  `exists_balanced_of_rail_certificates` with the certificate hypothesis
  replaced by this scalar condition.

**Written block form.** `exists_balanced_of_written_blocks` adds a level
function `lvl`, the block index, with two hypotheses:
`ordinal : Branch z → Branch w → lvl z < lvl w → z < w` and
`bottom : Branch z → z ≠ b → lvl b < lvl z`. An initial chain is a run of
one-label levels. At a cut with incomparable heads, both heads lie on level
`k = lvl x`. Put `H = |{branch z : lvl z < k}|`. Let `i, j` be the numbers of
level-`k` labels in `X.take I` and `Y.take J`. The hypothesis
`WrittenBlockCondition` is then exactly the written one:

    i + j > 0:  A * B ≤ (H − 1 + max (min i j) |i − j|) * (A + B);
    i = j = 0:  for some q₁, q₂ in the prefix dominating it,
                A * B ≤ (Γ − H − 1) * (A + B),
                Γ = max (H + min d₁ d₂) (2 max d₁ d₂),  d_s = |D(q_s)|.

It is required only at rail cuts that are ideals containing `b` and have two
incomparable heads. `scalar_of_written` derives the rail scalar condition from
it, with `s` the written slack. The anchors are those of the written proof:
the last level-`k` labels of the two prefixes, the label ending the longer
prefix repeated, or `q₁, q₂`. `levelAnchor_bound` gives
`|D(X[I−1])| ≥ H + i`. The cut satisfies `|D| ≤ H + i + j` and `C = |D| + 1`.

**Comparison with the written statement.** The written condition is
sufficient as stated, so no counterexample cut exists. The formal version makes
four points precise.

1. The written note assumes an initial chain of length `≥ 2`. The proof only
   needs `bottom` (`b` alone on the lowest level). This gives `H ≥ 1` at every
   incomparable cut, so the natural-number subtraction `H − 1` is harmless.
   When `i = j = 0`, `Γ ≥ H + 1` holds automatically.
2. `A, B` are counts of non-successors. In an ordinal block they equal
   `u_i − j` and `v_j − i` by `gateInc_eq_firstSucc`.
3. The written note asks for the condition at every incomparable cross pair.
   The formal version asks only at the incomparable heads of an ideal rail cut
   containing `b`. The one-high, comparable-head, empty-rail and final steps
   need no hypothesis.
4. The condition is strictly weaker than per-cut weighted certificates. On the
   77-cut example it fails exactly at the separating cut
   `{b,p,x0,x1,y0,y1,y2}`. There `C = 8`, `A = 8`, `B = 9`, and the best
   exact credit is `12`, so `72 > 4·17` ([log](scalar-vs-weighted.log)). That
   example still needs the clipped optimal anchor weights, which
   `wholeBranch_balanced` checks cut by cut.

## Instance: the offset-eight double-layer branch

`WrittenBlockExample.lean` builds the separation example of
[ordinal-block-credit.md](../lean-ordinal-prefix-credit/ordinal-block-credit.md)
on `Fin 25`, with tail length 9:

* `a = 0` is isolated, and `b = 1 < q = 2`;
* the layers `{3,4}` and `{5,6}` follow;
* the tail rails are `x_k = 7+k` and `y_k = 16+k`, with `x_i < y_j` iff
  `j ≥ i+8` and `y_j < x_i` iff `i ≥ j+8`.

All levels are ordinal. `decide +kernel` checks the order axioms, the rails,
the levels and the dominating maxima `x_8, y_8`. It also checks the written
condition at every incomparable cut (`written_table`).
`wholeBranch_balanced_written` then applies
`exists_balanced_of_written_blocks` and `half_of_isolated`. For `n = 25` some
branch label `z` has `1/3 ≤ Pr(a < z) ≤ 2/3`. No cut certificate is
generated or checked for this example. `replay-written.py` recomputes the 81
cuts independently.

## Exact replay of the 77-cut example

`WholeBranchExample.lean` builds the separating branch of
[whole-branch.py](../weighted-low-anchors/whole-branch.py) as a partial order
on `Fin 25`: `a = 0` is isolated; `b = 1 < p = 2` lies ordinally below
`x_k = 3+k` and `y_k = 14+k`; and the extra relations are `x0<y2`, `x1<y3`,
`y2<x2`, with transitive closure. The order axioms are proved by
`decide +kernel` over all triples. `table_valid` checks 155 generated
certificates, one for every proper rail cut containing `b`, ideal or not.
`table_covers` checks that every such cut has a certificate.
`wholeBranch_balanced` then states, for every `n`:

    ∃ z, Branch 0 1 z ∧ t ≤ 3 * c z ∧ 3 * c z ≤ 2 * t

For `n = 25` this says that some `z` in the branch has
`1/3 ≤ Pr(a < z) ≤ 2/3` over the 25-element poset's linear extensions.

The Python replay (`replay-cuts.py`, [log](replay-cuts.log)) enumerates the
100 proper ideals containing `b` and uses exactly the Lean inequalities.
97 ideals have single-head certificates and 3 need the weighted one. These are:

* the separating cut `{b,p,x0,x1,y0,y1,y2}` with heads `x2,y3`, anchors
  `x1,y2`, and weights `(9,8)`. This is the cut where the older fixed-anchor
  test fails;
* `{b,p}` with heads `x0,y0`, anchors `b,p`, and weights `(2,2)`;
* `{b,p,x0,x1,x2,y0,y1,y2}` with heads `x3,y3`, anchors `b,x2`, and weights
  `(8,8)`.

The last two have deficit zero on one anchor. That is the repeated-anchor
rule written as a weighted certificate. `gen-example.py` produces the Lean file
from `WholeBranchExample.lean.in`
([log](gen-example.log)); its output is re-checked by the kernel, so the
generator is untrusted.

## Replay

Use one Lean process at a time; every module is built with the `-M2450`
memory cap. The example module checks in about 25 s on the Windows machine
used here.

```sh
python3 check-lean.py /path/to/new-build-dir \
  --lean /path/to/lean-4.36.0/bin/lean \
  --lean-path "<Mathlib fc4f59e build and dependency lib dirs, plus Lean lib>" \
  --mathlib /path/to/mathlib-checkout --memory 2450
python3 replay-cuts.py
python3 gen-example.py   # regenerates WholeBranchExample.lean byte-for-byte
python3 replay-written.py > replay-written.log
python3 scalar-vs-weighted.py > scalar-vs-weighted.log
```

The runner first checks the Mathlib commit and Lean commit. It then extracts
the pinned archive of earlier prerequisites, stages every source with LF line
endings, and checks its SHA-256 (see [SHA256SUMS](SHA256SUMS)). It forbids
`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, and `extern` in
the new sources. It builds the new and bridge modules with warnings as errors
and requires the 29 listed axiom audits. The archived prerequisites are built
without `-DwarningAsError` because they emit style warnings on this toolchain,
as recorded for the [bridge](../weighted-low-anchors/poset-audit.log). The
committed log is a Windows 11 build. A Linux rebuild was not run, because of
the shared-memory limit at the time.

## What remains open

1. **Weighted certificates symbolically.** The written scalar condition is
   now a theorem (see above). It uses the unclipped two-anchor credit, so it is
   weaker than the clipped optimal-weight test of
   [weighted-low-anchors](../weighted-low-anchors/README.md). On the 77-cut
   example it fails at the separating cut, and `wholeBranch_balanced` still
   relies on per-cut certificates. A symbolic block condition in terms of the
   clipped budget `2M = 2U − 2αβ/(α+β)` has not been formulated or proved.
2. **Global scope.** The theorems concern one good pair and its exclusive
   branch. They assume that `Pr(a<b) ≤ 1/2` and that two increasing rails
   cover the branch, which at most two labels dominate. They do not show that
   an arbitrary width-three poset has a good pair whose branch satisfies the
   scalar or certificate hypothesis. The 1/3–2/3 conjecture for width three
   remains open here. See [global-reduction](../global-reduction/README.md).
   In width three, `half` weakens to `3c(b) ≤ 2t` and the maxima hypothesis is
   automatic (kernel-checked). The certificate hypothesis holds for some pair in
   every poset with at most 9 elements, but in 9 posets with
   10 elements no good pair with `3c(b) ≤ 2t` satisfies it (computed). In each such
   pair the failure is a fork directly above `b`, where these certificates
   provably cannot exist.
3. Certificates use only the single and weighted pair tests. Cuts that need
   richer pooling, such as more than two heads or other anchor weightings, are
   outside these theorems.
