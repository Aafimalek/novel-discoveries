# Coverage audit: what the exact minimum 18 still needs in Lean

**2026-12-01: done.** The lower bound is a kernel-checked Lean theorem in one environment:
`LatinGap.Strengthen17.eighteen_le : ∀ D : Design 6, Linear D → Saturated D → 18 ≤ D.card`
(`order17-lean-strengthen/MinimumEighteen.lean`, 2,280-module closure), whose
`#print axioms` is `propext, Classical.choice, Quot.sound`. It composes
`Strengthen17.card_ne_17` (size 17, all cases, `SeventeenClosed.lean`) with
`LatinGap.Small.seventeen_le` (sizes ≤ 16, branch `research/claude-euler-small-20261130`).
The audit module `order17-lean-strengthen/EulerMinimumAudit.lean` puts the witness
`EulerOfficers.exists_maximal_eighteen` in the same environment and proves
`euler_officers_minimum : IsLeast {n | ∃ D : Design 6, Linear D ∧ Saturated D ∧ D.card = n} 18`
(standard axioms, 2,282-module closure). The axiom list shows that no SAT certificate is assumed:
every refutation the bound uses is an LRAT proof replayed in the kernel. The table below is the history of the audit.

Target theorem (proved 2026-12-01, see above):

    ∀ D : Design 6, Linear D → Saturated D → 18 ≤ D.card
    together with  ∃ D, Linear D ∧ Saturated D ∧ D.card = 18.

Audit date 2026-11-29, updated 2026-11-30, branch `research/claude-euler-20261129`. Evidence labels:
**K** = kernel-checked Lean theorem with axiom audit `propext, Classical.choice, Quot.sound`;
**K(sep)** = kernel-checked, but each case is in its own build, not yet composed into one environment;
**D** = independently checked SAT certificate (DRAT-trim/lrat-check) for a generated CNF;
**W** = written proof only.

| Component | Statement | Evidence | Lean gap |
|---|---|---|---|
| Upper witness | `EulerOfficers.exists_maximal_eighteen` | **K** | none |
| Sizes ≤ 13 | `LatinGap.six_lower_bound : 14 ≤ D.card` | **K** | none |
| Size 14, 15 | 13 normalized formulas | 6 formulas **K** (LRAT replay of formula only), 7 **D**; reduction **W** (paper) | Reduction from designs to formulas; 7 refutations |
| Size 16 | 10 cases (`order16/`) | **D**; reduction **W** | Everything |
| Size 17, degree 0 | Cauchy/triangle-free argument | **K**: `Structure17.seventeen_no_freq_zero` ([order17-lean-structure](order17-lean-structure/README.md)) | none |
| Size 17, degree 1 | 27 formulas (`order17-exact/degree-one`) | **D**; several numbered refutations **K**; reduction **W** | Geometry→CNF link for this family; remaining refutations |
| Size 17, degree facts | min freq ≥ 1; min freq ≥ 3 impossible; dichotomy freq-1 / (min 2 with a low in every group) | **K**: `seventeen_degree_dichotomy`, `seventeen_not_min_three` | none |
| Size 17, degree 2, case split 1–5 | Exhaustive selection of the five sub-cases | **K**: `Structure17.minTwo_case_split` (each case an explicit `Prop`); normalization of each case to its archived formulas **W** | Per-case geometry→CNF links |
| Size 17, all low pairs used | 17 diagrams C01–C17 | **K, one environment**: `AllUsedComplete.allUsed_seventeen_impossible` and `Structure17.not_allUsedCase` / `minTwo_remaining_cases` ([order17-lean-allused-unified](order17-lean-allused-unified/README.md)) | none |
| Size 17, two neighbours in one group | 1 formula (q2) | **K**: `Families.Q2Linked.no_design_two_neighbors_one_group` ([order17-lean-families](order17-lean-families/README.md); geometry→CNF, 13,843-row core, kernel LRAT replay, `exactRawCore`) | Join to `minTwo_remaining_cases` in one environment |
| Size 17, two groups, high profile | 3 formulas | **D**; reduction **W**. Their README orders the two words through x like the single-overlap case, so the same anchor-order rows must be re-checked before linking | Anchor-order check, geometry link, refutation |
| Size 17, two groups, low profile | 6 formulas | **D**; reduction **W** | same |
| Size 17, single overlap | 1 formula | `one_geometry_model` **K** (families branch). **Correction:** the archived `one` CNF contains four anchor-order rows not justified by the written argument; the corrected 74,806-row CNF is **D** (drat-trim + lrat-check) | Kernel refutation (the LRAT is 1.38 GB; needs a smaller certificate) |
| Size 17, zero overlap | 1 formula | `zero_geometry_model`, `no_design_zero_overlap_of_refutation` **K**; **D** | Kernel refutation: the archived proof has 9,218 RAT lemmas and the replay driver accepts pure RUP only, so a `--plain` RUP proof of the core is needed |

**2026-11-30 status.** The all-used family is closed unconditionally in Lean and joined to the case split, so at size 17 with minimum frequency two only cases 2–5 remain. A Lean agent works on sizes 14–16 (branch `research/claude-euler-small-20261130`).

So, relative to the full minimum, the formal part is the witness, the bound 14, and the all-used
size-17 family case by case, plus (2026-11-30) the size-17 structural split: degree zero,
the degree facts and the exhaustive case split 1–5. The all-used family is the only family with a
geometry-to-CNF link in Lean.

## Composing the all-used family (done 2026-11-30; history below)

`order17-lean-c15-c17-geometry-link/ArchiveClosure.lean` proves
`AllUsedArchiveClosure.impossible` from the C14 link plus explicit
`NoModel` hypotheses for C15–C17 and the thirteen earlier diagrams. Those are exactly
C01–C09, C11–C13 and `Pilot` (`[111,1012,1203,1320]`). Discharging every hypothesis in
one environment has two concrete obstacles found in this audit:

1. **Duplicate base modules.** C14–C17 are built on the flattened
   `C14GeometryDeps00–06` modules. C01–C13 import the project modules
   `EulerAllUsedFullGeometry`/`EulerAllUsedConditionalRefutations`. Both declare
   `LatinGap.PairEncoding.*`, so they cannot be imported together. Rebuild C01–C13
   on the `C14GeometryDeps` base (their cores are small: e.g. C01 has 2,215 rows), or
   rebuild C14–C17 on the project modules.
2. **Memory.** Importing one complete C17 chain and the geometry needs 3.1–4.5 GB RSS.
   C14–C17 together are about 6 GB of objects, so the composition needs a single
   process with a cap of about 10 GB. That requires a larger WSL memory limit. An
   alternative is a statement-only import through Lean's module system
   (`module`/`public import`, which this Mathlib pin already uses).
   That alternative requires checking that `#print axioms` still traverses the imported
   proofs.

Clean Linux rebuilds of the C15 and C16 kernel chains with the same
`FastRupDriver` as C17 were started for step 1.
