# Size 17, degree one: kernel-checked

Goal: kernel-check that no linear saturated `Design 6` with 17 words has a label
of frequency one, i.e. exclude the degree-one branch of
`Structure17.seventeen_degree_dichotomy`. The closing statement is

    LatinGap.PairEncoding.DegreeOne.no_freq_one :
      ∀ {D : Design 6}, Linear D → Saturated D → D.card = 17 → ¬ ∃ x : Label 6, freq D x = 1

Evidence labels: **K** kernel-checked (strict build, `#print axioms` exactly
`propext, Classical.choice, Quot.sound`); **D** LRAT certificate checked by
`lrat-check` (and lrat-trim); **W** written only.

## Approach: one Lean-justified formula instead of the 27 archived formulas

The archived degree-one audit (`../order17-exact/degree-one`) splits into 27
formulas after long written reductions (patterns 112/122/222, matching cuts,
"unique leaf", count shapes). Formalizing those reductions row by row would be
far larger than the SAT work. Following the anchor-order lesson (every row must
be proved from the geometry), this directory uses one formula `degOneCNF []`
whose every row is proved in Lean (`DegOneCNF.degOneCNF_holds`, **K**):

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
| **all-group degree rows** `extraDegreeRows`: a label's frequency equals its number of used neighbours in *each* other group, not only in its archived degree partner | `DegOneCNF.patternCount_orient`, `extraRow_holds` (`card_neighbors` of a linear design) |
| case block `pins` (optional unit literals) | `noModel_split` (propositional) |

None of the archived 112/122/222 reductions, matching cuts or isolated-word row
is used. The all-group degree rows were added on 2026-12-01: without them the
partner profile 122 alone needed ~50M LRAT hints (CaDiCaL, 212 s) and 222 was
harder; with them the whole formula `degOneCNF []` (210,008 rows) is refuted by
CaDiCaL 2.1.3 in 21 s. No case split is needed (`logs/sat/cube-exploration.md`).

## Status

| Piece | Evidence |
|---|---|
| `DegOneNormal`, `DegOneValuation` (normalization, common valuation) | K (`logs/mod-receipts.jsonl`) |
| `DegOneCNF` v2 with `extraDegreeRows`, `degOneCNF_holds` | K (`logs/DegOneCNF.log`, receipt in `logs/v2/mod-receipts-v2.jsonl`) |
| `DegOneBlocks` v2 (`Mem.extraDegree`) | K (`logs/DegOneBlocks.log`) |
| Refutation of `degOneCNF []` (`DOne`): CaDiCaL `--lrat` → lrat-trim → renumbered core, 27,390 core rows, 59,495 lemmas, 2,002,657 hints | D (`logs/sat/DOne-*.log`) |
| `DOneLinked.noModel`: 64 geometry bands (every core row proved a row of `degOneCNF []`), `exactRawCore`, 17 kernel LRAT bands + terminal (`Euler.Families.DOne.coreUnsat`) | K (`logs/v2/DOne/`, 99 modules, receipts with source/object SHA-256) |
| `DegOneMain`: `noModel_root`, `model_of_freq_one`, **`no_freq_one`** | K (`logs/v2/DegOneMain.log`) |
| `SeventeenAfterDegreeOne`: `Structure17.seventeen_min_two`, **`seventeen_cases_after_degree_one`** (size 17 ⇒ `TwoGroupsCase ∨ SingleOverlapCase ∨ ZeroOverlapCase`), built with `MinTwoAfterQ2` in the shared environment | K (`logs/v2/SeventeenAfterDegreeOne.log`, 1,203 s, peak 4.6 GB, `-M11000`) |
| `AuditDegreeOne`: both statements restated from scratch (`audit_no_freq_one`, `audit_seventeen_cases`) | K (`logs/v2/AuditDegreeOne.log`, 1,825 s, peak 4.5 GB) |

The join search path is `logs/v2/join-c17-lean-path.txt` (the c17 composition directories, as used by
the case-3 join) followed by this build's `lean` and `cases/DOne/build` directories and the pinned
Mathlib path. Every object present in both is byte-identical.

Earlier formulas D111, D114, DF3 (`logs/sat/D*-*.log`) refer to the v1 formula
without `extraDegreeRows` and are superseded.

## Files

| File | Content |
|---|---|
| `DegOneNormal.lean` | normalization: `shape_exists`, `sorted_exists`, `leaf_partner`, `group0_unique` |
| `DegOneValuation.lean` | common valuation with min-one excess counters, `common_model` |
| `DegOneCNF.lean` | `degOneCNF pins`, `degOneCNF_holds`, `noModel_split` |
| `DegOneBlocks.lean` | row-membership lemmas used by generated bands |
| `degone.py` | exact generator of `degOneCNF` (pure Python) with row recipes |
| `stage-degone.py` | core rows → Lean membership witnesses, banded modules, `CoreMatch`, `Linked` |
| `mktree.py` | case tree → `DegOneMain.lean` (a single leaf `DOne` suffices) |
| `tools/` | WSL drivers: `cadrefute.sh`, `mkcore.py`, `leaf.sh`, `leanbuild.py`, cube census |

## Reproduce the refutation

```sh
python3 degone.py DOne.cnf          # 210,008 rows, sha256 968b28a3…22c4
tools/cadrefute.sh DOne ""          # CaDiCaL 2.1.3 --lrat --no-binary, lrat-trim, mkcore.py, lrat-check
LEANMEM=4000 MAXROWS=600 MAXW=5000 tools/leaf.sh DOne ""
```

The base is the pinned flattened closure `C14GeometryDeps00–06`, regenerated
with `../order17-lean-c14-archived-first627/stage-geometry-build.py` from the
`ArchiveCoreBlocks.lean` in the c01 replay archive (all seven source hashes equal
`c14-geometry-build-units.txt`), plus `FamilyRename`, `FamilyCNF`,
`FamilyTransport`, `FastRupDriver` from `../order17-lean-families` and the
structure modules on a `LatinGap` shim, exactly as in `../order17-lean-allused-unified`.
The shared objects (`C14GeometryDeps06`, `LatinGap`, `EulerSeventeenDegrees`,
`FastRupDriver`, `Family*`) are byte-identical to those in the
`/var/tmp/claude-c17` join environment.
