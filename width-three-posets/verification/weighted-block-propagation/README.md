# Block propagation through every cut of the branch

**Kernel-checked propagation theorem with explicit hypotheses, and a
kernel-checked replay of the 77-cut example. Not a proof of the 1/3–2/3
conjecture for width three.** This connects the
[weighted-anchor bridge](../weighted-low-anchors/README.md) to a complete
propagation argument through the exclusive branch. The head gate bounds, the
final cut, and the passage from cuts to a balanced label are now Lean lemmas.
Before, they were written arguments.

## Evidence status

| Claim | Status |
|---|---|
| Static head gate bounds `C`, `C+A`, `C+B` (in general form) | Kernel-checked (`GateBounds.lean`) |
| Exact two-anchor credit `min(d_u,d_v)+|D(u)∪D(v)|` as a rank lower bound | Kernel-checked (`anchorSum_ge`) |
| Final cut `t ≤ c(m₁)+c(m₂)+c(b)` | Kernel-checked (`ranking_card_le_final_cut`) |
| Propagation through all ideals ⇒ balanced label | Kernel-checked (`exists_balanced_of_cut_certificates`) |
| Two-rail branch: only `(|X|+1)(|Y|+1)` prefix cuts need certificates | Kernel-checked (`exists_balanced_of_rail_certificates`) |
| `Pr(a<b) ≤ 1/2` for isolated `a` and minimal `b` | Kernel-checked (`half_of_isolated`) |
| 77-cut whole-branch example: some branch label is balanced | Kernel-checked (`wholeBranch_balanced`). Certificates come from an untrusted generator and are re-checked by `decide +kernel` |
| Every proper ideal of the example has a certificate (100 ideals) | Computation (`replay-cuts.py`), independently subsumed by the kernel check over all 155 proper rail cuts |
| The scalar block condition `AB ≤ s(A+B)` of the [written criterion](../lean-ordinal-prefix-credit/ordinal-block-credit.md) implies a certificate at every cut of an arbitrary ordinal two-rail sequence | **Written only, not formalized.** See "What remains open" |
| The example poset has width exactly three | Written observation (isolated `a` plus a two-rail branch); not used by any theorem |

All Lean results use Lean 4.36.0 (commit `611c117b…`) and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Every module builds with
`-DwarningAsError=true`. Each audited theorem depends only on `propext`,
`Classical.choice`, and `Quot.sound`. There is no `sorry`, `axiom`,
`native_decide`, or `implemented_by`. See the [build log](lean-audit.log).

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
```

The runner first checks the Mathlib commit and Lean commit. It then extracts
the pinned archive of earlier prerequisites, stages every source with LF line
endings, and checks its SHA-256 (see [SHA256SUMS](SHA256SUMS)). It forbids
`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, and `extern` in
the new sources. It builds the new and bridge modules with warnings as errors
and requires the 16 listed axiom audits. The archived prerequisites are built
without `-DwarningAsError` because they emit style warnings on this toolchain,
as recorded for the [bridge](../weighted-low-anchors/poset-audit.log). The
committed log is a Windows 11 build. A Linux rebuild was not run, because of
the shared-memory limit at the time.

## What remains open

1. **Symbolic block lemma.** In Lean, certificates are still checked cut by
   cut. That is finite and mechanical for any concrete two-rail branch, but
   not a symbolic theorem. The open step is: for an abstract ordinal
   two-rail block sequence satisfying the written scalar condition
   `AB ≤ s_ij(A+B)`, produce a `CutCertificate` at every rail cut. This needs
   the identification `|earlierGate x_i y_j| = C`,
   `|pooledUpper x_i| = C + A`, plus the anchor credit `Γ` or
   `2H+i+j+M` from the [written proof](../lean-ordinal-prefix-credit/ordinal-block-credit.md).
2. **Global scope.** The theorem concerns one good pair and its exclusive
   branch. It assumes the branch is dominated by at most two labels and that
   `Pr(a<b) ≤ 1/2`. It does not show that an arbitrary width-three poset has
   a good pair whose branch satisfies the certificate hypothesis. The
   1/3–2/3 conjecture for width three remains open here.
3. Certificates use only the single and weighted pair tests. Cuts that need
   richer pooling, such as more than two heads or other anchor weightings, are
   outside this theorem.
