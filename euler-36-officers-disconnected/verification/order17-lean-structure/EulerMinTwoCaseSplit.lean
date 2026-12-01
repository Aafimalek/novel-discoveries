import EulerSeventeenDegrees
import EulerAllUsedFrequencies

/-!
# Size 17, minimum frequency two: the exhaustive case split 1–5

This file formalizes the "Degree two" case selection of
`order17-exact/README.md` for a linear saturated order-six design `D`
with `D.card = 17` and all frequencies at least two.  A *low* label has
frequency exactly two.  An *unused low pair* is a pair of low labels in
different groups that do not co-occur; a *common neighbour* of it in a
group `k` is a value used with both labels.

The five cases, each an explicit `Prop`:

1. `AllUsedCase`: all low-low pairs are used.  Then there is exactly one
   low per group, the four lows form a word `w ∈ D`, all other labels have
   frequency three, and each low label `(i, w i)` lies in exactly one more
   word `outer i`, which contains no other low label.
2. `TwoNeighborsCase`: some unused low pair has two common neighbours
   `a ≠ b` in one group `k`.  Then both labels have neighbour set `{a,b}` in
   `k`, there is no common neighbour in the opposite group `l`, the
   candidate sets in `k` and `l` have sizes `4` and `2`, all `4 × 2`
   candidate pairs are used, and both `l`-candidates have frequency `≥ 4`.
3. `TwoGroupsCase`: no unused low pair has two common neighbours in one
   group, and some unused low pair has a common neighbour `a` in `k` and `b`
   in `l` (`k ≠ l`).  These are its only common neighbours, one of the three
   overlap diagrams holds (at most one of the two low labels has a word
   through both `a` and `b`), and the profile split holds: all groups have at
   least four labels of frequency `≥ 3`, or a group among the two low labels'
   groups has at least three lows, or (none of those two groups does and)
   one of the other two groups has at least three lows.
4. `SingleOverlapCase`: neither of the previous overlap patterns occurs for
   any unused low pair, and some unused low pair has exactly one common
   neighbour.
5. `ZeroOverlapCase`: some unused low pair exists and no unused low pair has
   a common neighbour.

`minTwo_case_split` proves `1 ∨ 2 ∨ 3 ∨ 4 ∨ 5`.
-/

namespace LatinGap.Structure17
open Finset
open scoped BigOperators

section Defs
variable {n : ℕ}

/-- Two low (frequency-two) labels in different groups that are not used
together. -/
def UnusedLowPair (D : Design n) (x y : Label n) : Prop :=
  x.1 ≠ y.1 ∧ freq D x = 2 ∧ freq D y = 2 ∧ ¬ Used D x y

/-- `(k, a)` is used with both `x` and `y`. -/
def CommonNbr (D : Design n) (x y : Label n) (k : Coord) (a : Fin n) : Prop :=
  Used D x (k, a) ∧ Used D y (k, a)

/-- Every pair of low labels in different groups is used. -/
def AllLowPairsUsed (D : Design n) : Prop :=
  ∀ x y : Label n, x.1 ≠ y.1 → freq D x = 2 → freq D y = 2 → Used D x y

/-- Some unused low pair has two distinct common neighbours in one group. -/
def TwoCommonInOneGroup (D : Design n) : Prop :=
  ∃ (x y : Label n) (k : Coord) (a b : Fin n),
    UnusedLowPair D x y ∧ a ≠ b ∧ CommonNbr D x y k a ∧ CommonNbr D x y k b

/-- Some unused low pair has common neighbours in two different groups. -/
def CommonInTwoGroups (D : Design n) : Prop :=
  ∃ (x y : Label n) (k l : Coord) (a b : Fin n),
    UnusedLowPair D x y ∧ k ≠ l ∧ CommonNbr D x y k a ∧ CommonNbr D x y l b

/-- Some unused low pair has a common neighbour. -/
def SomeCommon (D : Design n) : Prop :=
  ∃ (x y : Label n) (k : Coord) (a : Fin n), UnusedLowPair D x y ∧ CommonNbr D x y k a

/-- Some word through `x` has value `a` in `k` and `b` in `l`. -/
def ThroughBoth (D : Design n) (x : Label n) (k l : Coord) (a b : Fin n) : Prop :=
  ∃ w ∈ D, w x.1 = x.2 ∧ w k = a ∧ w l = b

/-- The three overlap diagrams: not both low labels have a word through both
common neighbours. -/
def OverlapDiagram (D : Design n) (x y : Label n) (k l : Coord) (a b : Fin n) : Prop :=
  (ThroughBoth D x k l a b ∧ ¬ ThroughBoth D y k l a b) ∨
  (¬ ThroughBoth D x k l a b ∧ ThroughBoth D y k l a b) ∨
  (¬ ThroughBoth D x k l a b ∧ ¬ ThroughBoth D y k l a b)

/-- The profile selection of case 3: high profile, or a group with at least
three lows among the two low labels' groups, or otherwise among the other
two groups. -/
def ProfileSplit (D : Design n) (x y : Label n) : Prop :=
  (∀ g : Coord, 4 ≤ highCount D g) ∨
  (∃ g : Coord, (g = x.1 ∨ g = y.1) ∧ 3 ≤ lowCount D g) ∨
  ((∀ g : Coord, (g = x.1 ∨ g = y.1) → lowCount D g ≤ 2) ∧
    ∃ g : Coord, g ≠ x.1 ∧ g ≠ y.1 ∧ 3 ≤ lowCount D g)

end Defs

section Cases

/-- Case 1: all low pairs used, with the forced central word. -/
def AllUsedCase (D : Design 6) : Prop :=
  AllLowPairsUsed D ∧
  ∃ w ∈ D, (∀ i : Coord, freq D (i, w i) = 2) ∧
    (∀ (i : Coord) (a : Fin 6), a ≠ w i → freq D (i, a) = 3) ∧
    ∃ outer : Coord → Word 6, Function.Injective outer ∧
      ∀ i : Coord, outer i ∈ D ∧ outer i ≠ w ∧ outer i i = w i ∧
        (∀ j : Coord, j ≠ i → outer i j ≠ w j) ∧
        incident D (i, w i) = {w, outer i}

/-- Case 2: two common neighbours in one group, with the forced `4 × 2`
rectangle on the opposite side. -/
def TwoNeighborsCase (D : Design 6) : Prop :=
  ∃ (x y : Label 6) (k l : Coord) (a b : Fin 6),
    UnusedLowPair D x y ∧ x.1 ≠ k ∧ x.1 ≠ l ∧ y.1 ≠ k ∧ y.1 ≠ l ∧ k ≠ l ∧
    a ≠ b ∧ CommonNbr D x y k a ∧ CommonNbr D x y k b ∧
    neighbors D x k = {a, b} ∧ neighbors D y k = {a, b} ∧
    (∀ c : Fin 6, ¬ CommonNbr D x y l c) ∧
    (candidates D x y k).card = 4 ∧ (candidates D x y l).card = 2 ∧
    (∀ c ∈ candidates D x y k, ∀ d ∈ candidates D x y l, Used D (k, c) (l, d)) ∧
    (∀ d ∈ candidates D x y l, 4 ≤ freq D (l, d))

/-- Case 3: a common neighbour in each remaining group (and no unused low
pair has two common neighbours in one group). -/
def TwoGroupsCase (D : Design 6) : Prop :=
  ¬ TwoCommonInOneGroup D ∧
  ∃ (x y : Label 6) (k l : Coord) (a b : Fin 6),
    UnusedLowPair D x y ∧ x.1 ≠ k ∧ x.1 ≠ l ∧ y.1 ≠ k ∧ y.1 ≠ l ∧ k ≠ l ∧
    CommonNbr D x y k a ∧ CommonNbr D x y l b ∧
    (∀ g c, CommonNbr D x y g c → (g = k ∧ c = a) ∨ (g = l ∧ c = b)) ∧
    OverlapDiagram D x y k l a b ∧ ProfileSplit D x y

/-- Case 4: exactly one common neighbour for some unused low pair, and no
unused low pair has two common neighbours (in one group or in two). -/
def SingleOverlapCase (D : Design 6) : Prop :=
  ¬ TwoCommonInOneGroup D ∧ ¬ CommonInTwoGroups D ∧
  ∃ (x y : Label 6) (k : Coord) (a : Fin 6),
    UnusedLowPair D x y ∧ CommonNbr D x y k a ∧
    ∀ g c, CommonNbr D x y g c → g = k ∧ c = a

/-- Case 5: some unused low pair, and no unused low pair has a common
neighbour. -/
def ZeroOverlapCase (D : Design 6) : Prop :=
  (∃ x y : Label 6, UnusedLowPair D x y) ∧
  ∀ x y : Label 6, UnusedLowPair D x y → ∀ g c, ¬ CommonNbr D x y g c

end Cases

section Proofs
variable {D : Design 6}

theorem candidates_card_eq (x y : Label 6) (j : Coord) :
    (candidates D x y j).card = 6 - (neighbors D x j ∪ neighbors D y j).card := by
  rw [candidates, card_sdiff_of_subset (subset_univ _)]
  simp

/-- Two distinct common neighbours of an unused low pair in a group are the
whole neighbour sets there. -/
theorem neighbors_eq_pair (hD : Linear D) {x : Label 6} {k : Coord} (hxk : x.1 ≠ k)
    (hx : freq D x = 2) {a b : Fin 6} (hab : a ≠ b) (ha : Used D x (k, a))
    (hb : Used D x (k, b)) : neighbors D x k = {a, b} := by
  symm
  apply eq_of_subset_of_card_le
  · intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact (mem_neighbors hxk).2 ha
    · exact (mem_neighbors hxk).2 hb
  · exact ((card_neighbors hD hxk).trans (hx.trans (card_pair hab).symm)).le

/-- Case 2 analysis: two common neighbours in `k` forbid any common
neighbour in the opposite group `l` and force the `4 × 2` rectangle. -/
theorem two_neighbors_structure (hD : Linear D) (hS : Saturated D) (hc : D.card = 17)
    (hm : ∀ x : Label 6, 2 ≤ freq D x) {x y : Label 6} (hp : UnusedLowPair D x y)
    {k l : Coord} (hxk : x.1 ≠ k) (hxl : x.1 ≠ l) (hyk : y.1 ≠ k) (hyl : y.1 ≠ l)
    (hkl : k ≠ l) {a b : Fin 6} (hab : a ≠ b) (ha : CommonNbr D x y k a)
    (hb : CommonNbr D x y k b) :
    neighbors D x k = {a, b} ∧ neighbors D y k = {a, b} ∧
    (∀ c : Fin 6, ¬ CommonNbr D x y l c) ∧
    (candidates D x y k).card = 4 ∧ (candidates D x y l).card = 2 ∧
    (∀ c ∈ candidates D x y k, ∀ d ∈ candidates D x y l, Used D (k, c) (l, d)) ∧
    (∀ d ∈ candidates D x y l, 4 ≤ freq D (l, d)) := by
  obtain ⟨hxy, hx, hy, hU⟩ := hp
  have hNx := neighbors_eq_pair hD hxk hx hab ha.1 hb.1
  have hNy := neighbors_eq_pair hD hyk hy hab ha.2 hb.2
  have hK : (candidates D x y k).card = 4 := by
    rw [candidates_card_eq, hNx, hNy, union_self, card_pair hab]
  have rect : ∀ c ∈ candidates D x y k, ∀ d ∈ candidates D x y l, Used D (k, c) (l, d) :=
    fun c hc' d hd => candidate_rectangle hS hxy hxk hxl hyk hyl hkl hU hc' hd
  have hdeg : ∀ d ∈ candidates D x y l, 4 ≤ freq D (l, d) := fun d hd => by
    rw [← hK]
    exact card_candidates_le_freq hD (Ne.symm hkl) (fun c hc' => used_symm (rect c hc' d hd))
  have hlow : 3 ≤ (candidates D x y l).card → False := fun h3 => by
    have hsum := group_sum_lower (D := D) l (candidates D x y l) (t := 4) (m := 2) hdeg
      (fun c => hm (l, c))
    have hle : (candidates D x y l).card ≤ 6 := by
      simpa using card_le_univ (candidates D x y l)
    omega
  have hnone : ∀ c : Fin 6, ¬ CommonNbr D x y l c := fun c hcl => by
    have h := card_candidates_shared hD hxl hyl hcl.1 hcl.2
    rw [hx, hy] at h
    exact hlow (by omega)
  have hL : (candidates D x y l).card = 2 := by
    have hinter : neighbors D x l ∩ neighbors D y l = ∅ := by
      apply eq_empty_of_forall_notMem
      intro c hc'
      obtain ⟨h1, h2⟩ := mem_inter.mp hc'
      exact hnone c ⟨(mem_neighbors hxl).1 h1, (mem_neighbors hyl).1 h2⟩
    have hu := card_union_add_card_inter (neighbors D x l) (neighbors D y l)
    rw [hinter, card_empty, card_neighbors hD hxl, card_neighbors hD hyl, hx, hy] at hu
    rw [candidates_card_eq]
    omega
  exact ⟨hNx, hNy, hnone, hK, hL, rect, hdeg⟩

/-- Linearity: no two low labels of an unused pair both have a word through
the same two common neighbours. -/
theorem not_both_through (hD : Linear D) {x y : Label 6} (hp : UnusedLowPair D x y)
    {k l : Coord} (hkl : k ≠ l) {a b : Fin 6} :
    ¬ (ThroughBoth D x k l a b ∧ ThroughBoth D y k l a b) := by
  rintro ⟨⟨w, hw, hwx, hwk, hwl⟩, ⟨w', hw', hwy, hwk', hwl'⟩⟩
  have e : w = w' := hD hw hw' hkl (hwk.trans hwk'.symm) (hwl.trans hwl'.symm)
  subst e
  exact hp.2.2.2 ⟨hp.1, w, hw, hwx, hwy⟩

theorem overlapDiagram_of (hD : Linear D) {x y : Label 6} (hp : UnusedLowPair D x y)
    {k l : Coord} (hkl : k ≠ l) (a b : Fin 6) : OverlapDiagram D x y k l a b := by
  have h := not_both_through hD hp hkl (a := a) (b := b)
  unfold OverlapDiagram
  by_cases hx : ThroughBoth D x k l a b
  · exact Or.inl ⟨hx, fun hy => h ⟨hx, hy⟩⟩
  · by_cases hy : ThroughBoth D y k l a b
    · exact Or.inr (Or.inl ⟨hx, hy⟩)
    · exact Or.inr (Or.inr ⟨hx, hy⟩)

theorem profileSplit_of (hc : D.card = 17) (hm : ∀ x : Label 6, 2 ≤ freq D x)
    (x y : Label 6) : ProfileSplit D x y := by
  unfold ProfileSplit
  by_cases hhigh : ∀ g : Coord, 4 ≤ highCount D g
  · exact Or.inl hhigh
  right
  push Not at hhigh
  obtain ⟨g, hg⟩ := hhigh
  have hg3 : 3 ≤ lowCount D g := by
    have := (mintwo_group_profile hc hm g).2
    omega
  by_cases hin : ∃ g' : Coord, (g' = x.1 ∨ g' = y.1) ∧ 3 ≤ lowCount D g'
  · exact Or.inl hin
  right
  push Not at hin
  refine ⟨fun g' hg' => by have := hin g' hg'; omega, g, ?_, ?_, hg3⟩
  · intro e; have := hin g (Or.inl e); omega
  · intro e; have := hin g (Or.inr e); omega

/-- Case 1 analysis, from the existing all-used modules. -/
theorem allUsed_structure (hD : Linear D) (hc : D.card = 17)
    (hm : ∀ x : Label 6, 2 ≤ freq D x) (h1 : AllLowPairsUsed D) : AllUsedCase D := by
  classical
  have hall : ∀ (i j : Coord) (a b : Fin 6), i ≠ j →
      freq D (i, a) = 2 → freq D (j, b) = 2 → Used D (i, a) (j, b) :=
    fun i j a b hij ha hb => h1 (i, a) (j, b) hij ha hb
  choose w hwlow hwrest using all_used_profile hD hc hm hall
  have hwD : w ∈ D := all_used_low_word hD w hwlow
    (fun i j hij => hall i j (w i) (w j) hij (hwlow i) (hwlow j))
  obtain ⟨outer, hinj, hout⟩ := all_used_four_outer_words hD w hwD hwlow
  refine ⟨h1, w, hwD, hwlow, hwrest, outer, hinj, fun i => ?_⟩
  obtain ⟨hoD, hoi, hoj⟩ := hout i
  obtain ⟨j, hji⟩ : ∃ j : Coord, j ≠ i := by
    by_cases h : i = 0
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, Ne.symm h⟩
  have hne : outer i ≠ w := fun e => hoj j hji (congrFun e j)
  refine ⟨hoD, hne, hoi, hoj, ?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact mem_filter.mpr ⟨hwD, rfl⟩
    · exact mem_filter.mpr ⟨hoD, hoi⟩
  · change freq D (i, w i) ≤ _
    exact ((hwlow i).trans (card_pair (Ne.symm hne)).symm).le

/-- **The exhaustive degree-two case split at size 17.** -/
theorem minTwo_case_split (hD : Linear D) (hS : Saturated D) (hc : D.card = 17)
    (hm : ∀ x : Label 6, 2 ≤ freq D x) :
    AllUsedCase D ∨ TwoNeighborsCase D ∨ TwoGroupsCase D ∨
      SingleOverlapCase D ∨ ZeroOverlapCase D := by
  by_cases h1 : AllLowPairsUsed D
  · exact Or.inl (allUsed_structure hD hc hm h1)
  right
  by_cases h2 : TwoCommonInOneGroup D
  · left
    obtain ⟨x, y, k, a, b, hp, hab, ha, hb⟩ := h2
    have hxk : x.1 ≠ k := ha.1.1
    have hyk : y.1 ≠ k := ha.2.1
    obtain ⟨l, hxl, hyl, hkl⟩ : ∃ l : Coord, x.1 ≠ l ∧ y.1 ≠ l ∧ k ≠ l := by
      have h : ∀ p q r : Coord, p ≠ q → p ≠ r → q ≠ r →
          ∃ l : Coord, p ≠ l ∧ q ≠ l ∧ r ≠ l := by decide
      exact h _ _ _ hp.1 hxk hyk
    exact ⟨x, y, k, l, a, b, hp, hxk, hxl, hyk, hyl, hkl, hab, ha, hb,
      two_neighbors_structure hD hS hc hm hp hxk hxl hyk hyl hkl hab ha hb⟩
  right
  by_cases h3 : CommonInTwoGroups D
  · left
    obtain ⟨x, y, k, l, a, b, hp, hkl, ha, hb⟩ := h3
    refine ⟨h2, x, y, k, l, a, b, hp, ha.1.1, hb.1.1, ha.2.1, hb.2.1, hkl, ha, hb,
      ?_, overlapDiagram_of hD hp hkl a b, profileSplit_of hc hm x y⟩
    intro g c hgc
    by_cases hgk : g = k
    · subst hgk
      left
      refine ⟨rfl, ?_⟩
      by_contra hca
      exact h2 ⟨x, y, g, c, a, hp, hca, hgc, ha⟩
    · by_cases hgl : g = l
      · subst hgl
        right
        refine ⟨rfl, ?_⟩
        by_contra hcb
        exact h2 ⟨x, y, g, c, b, hp, hcb, hgc, hb⟩
      · exfalso
        -- `g`, `k`, `l` would be three distinct groups outside `{x.1, y.1}`.
        have hxg : x.1 ≠ g := hgc.1.1
        have hyg : y.1 ≠ g := hgc.2.1
        have hcount : ∀ p q r s t : Coord, p ≠ q → p ≠ r → p ≠ s → p ≠ t →
            q ≠ r → q ≠ s → q ≠ t → r ≠ s → r ≠ t → s ≠ t → False := by decide
        exact hcount x.1 y.1 k l g hp.1 ha.1.1 hb.1.1 hxg ha.2.1 hb.2.1 hyg hkl
          (Ne.symm hgk) (Ne.symm hgl)
  right
  by_cases h4 : SomeCommon D
  · left
    obtain ⟨x, y, k, a, hp, ha⟩ := h4
    refine ⟨h2, h3, x, y, k, a, hp, ha, fun g c hgc => ?_⟩
    by_cases hgk : g = k
    · subst hgk
      refine ⟨rfl, ?_⟩
      by_contra hca
      exact h2 ⟨x, y, g, c, a, hp, hca, hgc, ha⟩
    · exact (h3 ⟨x, y, k, g, a, c, hp, Ne.symm hgk, ha, hgc⟩).elim
  · right
    refine ⟨?_, fun x y hp g c hgc => h4 ⟨x, y, g, c, hp, hgc⟩⟩
    unfold AllLowPairsUsed at h1
    push Not at h1
    obtain ⟨x, y, hxy, hx, hy, hU⟩ := h1
    exact ⟨x, y, hxy, hx, hy, hU⟩

end Proofs

end LatinGap.Structure17
