# Size-17 structural split in Lean

These modules formalize the *written* structural parts of
[`order17-exact/README.md`](../order17-exact/README.md): the degree-zero
Cauchy argument, the degree facts, and the exhaustive degree-two case
selection 1–5. They do **not** refute any case; the per-case SAT
refutations and their geometry-to-CNF links are separate (see
[`MINIMUM-18-LEAN-COVERAGE.md`](../MINIMUM-18-LEAN-COVERAGE.md)).

Throughout, `D : Design 6` is a `LatinGap` design (`Finset (Fin 4 → Fin 6)`),
`Linear D` and `Saturated D` are the `LatinGap` definitions, and
`freq D x` is the number of words through label `x`.

## Evidence status

**Kernel-checked** (clean build `-DwarningAsError=true`, `#print axioms`
reports only `propext, Classical.choice, Quot.sound`; see `build.log`):

| Module | Theorem | Statement |
|---|---|---|
| `EulerDegreeZeroCauchy` | `sq_le_two_card_of_freq_zero` | `Linear D → Saturated D → freq D z = 0 → n^2 ≤ 2 * D.card` (any order `n`) |
| | `seventeen_no_freq_zero` | `Linear D → Saturated D → D.card = 17 → freq D z ≠ 0` |
| `EulerSeventeenDegrees` | `seventeen_freq_pos` | size 17 ⇒ `∀ x, 1 ≤ freq D x` |
| | `seventeen_exists_le_two` | size 17 ⇒ every group has a label of frequency `≤ 2` |
| | `seventeen_not_min_three` | size 17 ⇒ `¬ ∀ x, 3 ≤ freq D x` |
| | `mintwo_low_in_every_group` | size 17, min freq 2 ⇒ every group has a label of frequency exactly 2 |
| | `seventeen_degree_dichotomy` | size 17 ⇒ (min freq ≥ 1 and some freq 1) ∨ (min freq ≥ 2 and every group has a freq-2 label) |
| | `seventeen_leaves_used`, `seventeen_leaves_same_word`, `seventeen_leaf_unique_in_group` | degree-one family: frequency-one labels in different groups share their unique word; at most one per group once another group has one |
| | `mintwo_group_excess`, `mintwo_group_profile` | min freq 2: `∑ (f−2) = 5` per group; `1 ≤ lowCount` and (`4 ≤ highCount` ∨ `3 ≤ lowCount`) |
| `EulerMinTwoCaseSplit` | `minTwo_case_split` | size 17, min freq 2 ⇒ `AllUsedCase D ∨ TwoNeighborsCase D ∨ TwoGroupsCase D ∨ SingleOverlapCase D ∨ ZeroOverlapCase D` |
| | `two_neighbors_structure` | case 2: neighbour sets `{a,b}`, no common neighbour in the opposite group, candidate sizes 4 and 2, `4×2` rectangle used, both `l`-candidates of frequency ≥ 4 |
| | `allUsed_structure` | case 1: one low per group, forming a word `w ∈ D`, all other labels frequency 3, four distinct outer words `incident D (i, w i) = {w, outer i}` |
| `EulerSeventeenStructure` | `seventeen_structure` | size 17 ⇒ `DegreeOneFamily D ∨ DegreeTwoFamily D` (bundles all of the above) |
| `EulerStructurePairKey` | `not_twoCommonInOneGroup_iff`, `not_commonInTwoGroups_iff`, `no_common_iff` | the case hypotheses restated over `PairKey 6` in the exact bodies of the archived `NoTwoOnOneSide`, `NoTwoSides`, `NoOverlap` |

The five cases are explicit `Prop`s in `EulerMinTwoCaseSplit.lean`:

1. `AllUsedCase` — all low–low pairs used, plus the forced central word and outer words.
2. `TwoNeighborsCase` — an unused low pair with two common neighbours in one group, plus the forced `4 × 2` rectangle.
3. `TwoGroupsCase` — not case 2; an unused low pair with a common neighbour in each remaining group; these are its only common neighbours; one of the three overlap diagrams (`OverlapDiagram`); and the profile selection (`ProfileSplit`: high profile, or a group with ≥ 3 lows among the pair's groups, or else among the other two).
4. `SingleOverlapCase` — neither of the above for any unused low pair; some unused low pair has exactly one common neighbour.
5. `ZeroOverlapCase` — an unused low pair exists and no unused low pair has a common neighbour.

**Written only** (not formalized here): the normalization (relabelling of
values and groups) of each case to the archived diagrams/formulas — e.g.
"choose it as group 0 … or as group 2" in case 3 is formalized only as the
existence statement `ProfileSplit`, not as a symmetry reduction; the
27-pattern normalization of the degree-one family.

**Computed** (outside Lean): the SAT refutations of each normalized case
(DRAT-trim certificates), plus the separate per-diagram Lean refutations of
the all-used family.

## What remains for an end-to-end Lean proof of minimum 18

* For each case Prop above, a Lean reduction to the archived CNF (only the
  all-used family has one, `order17-lean-allused-full-geometry`) and a
  Lean refutation of that CNF.
* The degree-one family (27 formulas).
* Sizes 14–16 (reductions and refutations).

## Build

```
bash build.sh OUT_DIR            # fresh directory; one lean process; -M2450
```

`build.sh` puts `OUT_DIR` and the `.lake/packages` of
`novel-discoveries/orthogonal-latin-square-gap/lean` (Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) on `LEAN_PATH` — the same paths
`lake env` uses — and compiles `LatinGap`, the three `order17-lean-all-used`
modules, the structure modules and `EulerPairEncoding` in dependency order
with Lean 4.36.0 (`611c117b`). Before each module it waits until Windows
reports at least 2,500,000 KB free. `build.log` records the source SHA-256
of every module and the axiom audits.

## Verified build (2026-11-30)

`build.log`: fresh output directory, all ten modules `ok`, `exit=0`, 28
`#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`.
No `sorry`, `axiom`, `native_decide` or `implemented_by` in the sources.
Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Windows, `-M2450`.

| Source | SHA-256 |
|---|---|
| `orthogonal-latin-square-gap/lean/LatinGap.lean` | `4401159e5e9d256baf40c0d375c40fdcecd24a7681e8725a0380159624076b5a` |
| `orthogonal-latin-square-gap/lean/EulerPairEncoding.lean` | `227852d73744354ccbde46cbb9ac2803d1ea8ac2741717cf9d6524d68ba09929` |
| `EulerDegreeZeroCauchy.lean` | `75f1b60b6345210e5c5f4b7d8eeacd83f693f107d36d2f1f27cc95203386e8ed` |
| `EulerSeventeenDegrees.lean` | `c37591d4e92ae5d646f79748c506d3f741fbd05e692a4b341c855c05bcf01bb5` |
| `EulerMinTwoCaseSplit.lean` | `2e3d5c0ee4926f3bdbff288c386cc8db35a5f80d8a21d5e59d1ad07bfb0a4025` |
| `EulerSeventeenStructure.lean` | `3245c0f45adc09728387b9ae3056b1678a572a531ae85f52b852fad9ceb5c09f` |
| `EulerStructurePairKey.lean` | `24455d595e5dd036586ea7d31ee190e537ab7251c893748fbd88e399cdb066b6` |
| `build.sh` | `ef005cca0300c9eceacda058c6b9886cabe9308b5eb7157d781adfc4b2f94695` |

The `order17-lean-all-used` module hashes are printed in `build.log`.
