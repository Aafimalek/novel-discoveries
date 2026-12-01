import EulerMinTwoCaseSplit

/-!
# Size 17: the complete structural top split

Every linear saturated order-six design with 17 words falls in exactly the
families treated by the SAT audit of `order17-exact`:

* the degree-one family: all frequencies are at least one, some label has
  frequency one, and any two frequency-one labels in different groups lie
  in one common word (their unique word); or
* the degree-two family: all frequencies are at least two, every group has
  a frequency-two label, every group satisfies the excess identity and
  profile dichotomy, and one of the five cases of `minTwo_case_split` holds.

Degree zero and minimum degree at least three are impossible.
-/

namespace LatinGap.Structure17
open Finset
open scoped BigOperators

/-- The degree-one family, with its leaf facts. -/
def DegreeOneFamily (D : Design 6) : Prop :=
  (∀ x : Label 6, 1 ≤ freq D x) ∧ (∃ x : Label 6, freq D x = 1) ∧
  ∀ x y : Label 6, x.1 ≠ y.1 → freq D x = 1 → freq D y = 1 →
    ∃ w ∈ D, incident D x = {w} ∧ incident D y = {w}

/-- The degree-two family, with its group profile and the five cases. -/
def DegreeTwoFamily (D : Design 6) : Prop :=
  (∀ x : Label 6, 2 ≤ freq D x) ∧
  (∀ g : Coord, ∃ a : Fin 6, freq D (g, a) = 2) ∧
  (∀ g : Coord, ∑ c : Fin 6, (freq D (g, c) - 2) = 5) ∧
  (∀ g : Coord, 1 ≤ lowCount D g ∧ (4 ≤ highCount D g ∨ 3 ≤ lowCount D g)) ∧
  (AllUsedCase D ∨ TwoNeighborsCase D ∨ TwoGroupsCase D ∨
    SingleOverlapCase D ∨ ZeroOverlapCase D)

/-- **Size-17 structure theorem.** -/
theorem seventeen_structure {D : Design 6} (hD : Linear D) (hS : Saturated D)
    (hc : D.card = 17) : DegreeOneFamily D ∨ DegreeTwoFamily D := by
  rcases seventeen_degree_dichotomy hD hS hc with ⟨hpos, hone⟩ | ⟨hm, hlow⟩
  · exact Or.inl ⟨hpos, hone, fun x y hxy hx hy =>
      seventeen_leaves_same_word hD hS hc hxy hx hy⟩
  · exact Or.inr ⟨hm, hlow, mintwo_group_excess hc hm, mintwo_group_profile hc hm,
      minTwo_case_split hD hS hc hm⟩

end LatinGap.Structure17

open LatinGap.Structure17 in
#print axioms sq_le_two_card_of_freq_zero
open LatinGap.Structure17 in
#print axioms seventeen_no_freq_zero
open LatinGap.Structure17 in
#print axioms seventeen_not_min_three
open LatinGap.Structure17 in
#print axioms seventeen_degree_dichotomy
open LatinGap.Structure17 in
#print axioms seventeen_leaves_used
open LatinGap.Structure17 in
#print axioms seventeen_leaves_same_word
open LatinGap.Structure17 in
#print axioms seventeen_leaf_unique_in_group
open LatinGap.Structure17 in
#print axioms mintwo_group_profile
open LatinGap.Structure17 in
#print axioms two_neighbors_structure
open LatinGap.Structure17 in
#print axioms allUsed_structure
open LatinGap.Structure17 in
#print axioms minTwo_case_split
open LatinGap.Structure17 in
#print axioms seventeen_structure
