# Size 17, degree one: Lean geometry link and kernel refutations (in progress)

Goal: kernel-check that no linear saturated `Design 6` with 17 words has a label
of frequency one, i.e. exclude the degree-one branch of
`Structure17.seventeen_degree_dichotomy`.

Evidence labels: **K** kernel-checked (strict build, `#print axioms` exactly
`propext, Classical.choice, Quot.sound`); **D** DRAT/LRAT certificate checked by
drat-trim and `lrat-check`; **W** written only; **staged** source written, not yet built.

## Approach: a Lean-justified formula instead of the 27 archived formulas

The archived degree-one audit (`../order17-exact/degree-one`) splits into 27
formulas after long written reductions (patterns 112/122/222, matching cuts,
"unique leaf", count shapes). Formalizing those reductions row by row would be
far larger than the SAT work. Following the anchor-order lesson (every row must
be proved from the geometry), this directory uses a new formula family
`degOneCNF pins` whose every row is proved in Lean from elementary facts:

| Block | Justification (Lean) |
|---|---|
| saturation, support, first-projection counter | archived base, `geometry_satisfies_archived_support_prefix`, `projection_seventeen_counter_iff` |
| min-one degree-excess counters (`∑ₐ (f−1) = 11` per group) | `DegOneValuation.excess_prefixOnes`, `sequentialExact_iff` |
| anchor word `0000`, thresholds `degreeBlock 1` with `freq (0,0) = 1` | `DegOneNormal.shape_exists` (coordinate and label renaming) |
| two leaves in different groups are used | `Structure17.seventeen_leaves_used` |
| free labels `1..5` sorted by frequency, lexicographic tie-break | `Families.sort_normalize` |
| partner frequencies `f(1,0) ≤ f(2,0) ≤ f(3,0)` | `DegOneNormal.exists_sorting_perm` |
| labels `1..5` of groups `1..3` have frequency `≥ 2`; a leaf partner forces the same in group 0 | `seventeen_leaves_same_word`, `seventeen_leaf_unique_in_group` |
| candidate-rectangle cuts (plain and shared neighbour) for all degree pairs `≤ 3` | `DegOneCNF.rect_sum`, `rect_sum_shared` |
| case block `pinRows` (unit threshold literals) | the case split |

None of the archived 112/122/222 reductions, matching cuts or isolated-word row
is used; the solver handles those cases directly.

## Files

| File | Content | Status |
|---|---|---|
| `DegOneNormal.lean` | normalization: `shape_exists`, `sorted_exists`, `leaf_partner`, `group0_unique` | staged |
| `DegOneValuation.lean` | common valuation with min-one excess counters, `common_model` | staged |
| `DegOneCNF.lean` | `degOneCNF pins`, `degOneCNF_holds`, `pinRows_holds` | staged |
| `DegOneBlocks.lean` | row-membership lemmas used by generated bands | staged |
| `degone.py` | exact generator of `degOneCNF` (pure Python) with row recipes | written |
| `stage-degone.py` | core rows → Lean membership witnesses, banded modules, `CoreMatch`, `Linked` | written |

The base is the pinned flattened closure `C14GeometryDeps00–06`, regenerated
with `../order17-lean-c14-archived-first627/stage-geometry-build.py` from the
`ArchiveCoreBlocks.lean` in the c01 replay archive (all seven source hashes equal
`c14-geometry-build-units.txt`), plus `FamilyRename`, `FamilyCNF`,
`FamilyTransport`, `FastRupDriver` from `../order17-lean-families` and the
structure modules on a `LatinGap` shim, exactly as in `../order17-lean-allused-unified`.
