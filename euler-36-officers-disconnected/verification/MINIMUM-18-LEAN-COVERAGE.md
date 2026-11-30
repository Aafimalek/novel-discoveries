# Coverage audit: what the exact minimum 18 still needs in Lean

Target theorem (not yet proved in Lean):

    ∀ D : Design 6, Linear D → Saturated D → 18 ≤ D.card
    together with  ∃ D, Linear D ∧ Saturated D ∧ D.card = 18.

Audit date 2026-11-29, branch `research/claude-euler-20261129`. Evidence labels:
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
| Size 17, degree 0 | Cauchy/triangle-free argument | **W** | Formalize (elementary, short) |
| Size 17, degree 1 | 27 formulas (`order17-exact/degree-one`) | **D**; several numbered refutations **K**; reduction **W** | Geometry→CNF link for this family; remaining refutations |
| Size 17, degree 2, case split 1–5 | Exhaustive selection of the five sub-cases | **W** | Formalize the split (frequency counting) |
| Size 17, all low pairs used | 17 diagrams C01–C17 | Each diagram: `CnnLinked.allUsed_geometry_except_cnn` **K(sep)**. C17 was closed in this branch. Geometry→CNF reduction **K** (`order17-lean-allused-full-geometry`) | One composed theorem. See below. |
| Size 17, two neighbours in one group | 1 formula | **K**: `Q2Linked.no_design_two_neighbors_one_group` (`order17-lean-families`) | none |
| Size 17, two groups, high profile | 3 formulas | **D**; reduction **W** | same |
| Size 17, two groups, low profile | 6 formulas | **D**; reduction **W** | same |
| Size 17, single overlap | 1 formula | geometry→CNF **K** (`one_geometry_model`) for the archived CNF minus 4 unjustified anchor-order rows; that corrected CNF **D** | kernel refutation (157 M resolution steps) |
| Size 17, zero overlap | 1 formula | geometry→CNF **K** (`zero_geometry_model`); conditional exclusion **K**; CNF **D** | kernel refutation (166 M resolution steps) |

So, relative to the full minimum, the formal part is the witness, the bound 14, the all-used
size-17 family case by case, and (branch `research/claude-euler-families-20261130`) the
two-neighbours-in-one-group family completely, plus geometry-to-CNF links for the
zero- and single-overlap families. The archived single-overlap formula
uses a group-1 degree-order symmetry break that its normalization does not justify; see
`order17-lean-families/README.md`. The double-overlap (two-groups) formulas need the same check.

## Composing the all-used family (next runnable step)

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
