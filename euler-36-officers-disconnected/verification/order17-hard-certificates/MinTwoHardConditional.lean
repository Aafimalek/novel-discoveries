import TwoGroupsJoinConditional
import HardRefutations

/-!
# Size 17, minimum frequency two, given the eight hard refutations

`minTwo_cases_after_q2` leaves cases 3, 4 and 5 of the degree-two split.  Given
`HardRefutations` (eight explicit clause lists have no Boolean model, checked by `cake_lpr`),
none of them occurs, so no linear saturated `Design 6` of size 17 has minimum frequency two.
-/

namespace LatinGap.Structure17
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families

/-- An unused low pair, oriented as a `PairKey` (as in `MinTwoAfterQ2`, where it is private). -/
theorem hard_pairKey_of_unusedLowPair {D : Design 6} {x y : Label 6}
    (h : UnusedLowPair D x y) :
    ∃ p : PairKey 6, UnusedLow D p ∧
      ((p.i, p.a) = x ∧ (p.j, p.b) = y ∨ (p.i, p.a) = y ∧ (p.j, p.b) = x) := by
  rcases lt_or_gt_of_ne h.1 with hlt | hgt
  · exact ⟨⟨x.1, y.1, hlt, x.2, y.2⟩, ⟨h.2.2.2, h.2.1, h.2.2.1⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨y.1, x.1, hgt, y.2, x.2⟩, ⟨fun hu => h.2.2.2 (used_symm hu), h.2.2.1, h.2.1⟩,
      Or.inr ⟨rfl, rfl⟩⟩

/-- The `PairKey` form of an unused low pair is an `UnusedLowPair`. -/
theorem unusedLowPair_of_unusedLow {D : Design 6} {p : PairKey 6} (hp : UnusedLow D p) :
    UnusedLowPair D (p.i, p.a) (p.j, p.b) :=
  ⟨ne_of_lt p.increasing, hp.2.1, hp.2.2, hp.1⟩

/-- Case 4 is impossible at size 17, given `RefutedOne`. -/
theorem not_singleOverlapCase_of_refutation (refuted : RefutedOne) {D : Design 6}
    (hD : Linear D) (hS : Saturated D) (hc : D.card = 17) (hm : ∀ x : Label 6, 2 ≤ freq D x) :
    ¬ SingleOverlapCase D := by
  rintro ⟨h1, h2, x, y, k, a, hu, hk, -⟩
  have n1 : NoTwoOnOneSide D := fun p k a b hp hab ha hb =>
    h1 ⟨(p.i, p.a), (p.j, p.b), k, a, b, unusedLowPair_of_unusedLow hp, hab, ha, hb⟩
  have n2 : NoTwoSides D := fun p k l a b hp hkl ha hb =>
    h2 ⟨(p.i, p.a), (p.j, p.b), k, l, a, b, unusedLowPair_of_unusedLow hp, hkl, ha, hb⟩
  obtain ⟨p, hp, hor⟩ := hard_pairKey_of_unusedLowPair hu
  have ov : Overlap D p k a := by
    rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · show Used D (p.i, p.a) (k, a) ∧ Used D (p.j, p.b) (k, a)
      rw [e1, e2]; exact hk
    · show Used D (p.i, p.a) (k, a) ∧ Used D (p.j, p.b) (k, a)
      rw [e1, e2]; exact ⟨hk.2, hk.1⟩
  exact no_design_single_overlap_of_refutation refuted hD hS hc hm n1 n2 ⟨p, k, a, hp, ov⟩

/-- Case 5 is impossible at size 17, given `RefutedZero`. -/
theorem not_zeroOverlapCase_of_refutation (refuted : RefutedZero) {D : Design 6}
    (hD : Linear D) (hS : Saturated D) (hc : D.card = 17) (hm : ∀ x : Label 6, 2 ≤ freq D x) :
    ¬ ZeroOverlapCase D := by
  rintro ⟨⟨x, y, hu⟩, hno⟩
  have n : NoOverlap D := fun p k a hp ha =>
    hno (p.i, p.a) (p.j, p.b) (unusedLowPair_of_unusedLow hp) k a ha
  obtain ⟨p, hp, -⟩ := hard_pairKey_of_unusedLowPair hu
  exact no_design_zero_overlap_of_refutation refuted hD hS hc hm n ⟨p, hp⟩

/-- Given the eight hard refutations, cases 3, 4 and 5 are all impossible at size 17. -/
theorem minTwo_cases_three_four_five_impossible_of_hard (H : HardRefutations) {D : Design 6}
    (hD : Linear D) (hS : Saturated D) (hc : D.card = 17) (hm : ∀ x : Label 6, 2 ≤ freq D x) :
    ¬ TwoGroupsCase D ∧ ¬ SingleOverlapCase D ∧ ¬ ZeroOverlapCase D :=
  ⟨not_twoGroupsCase_of_hard H.refutedHard hD hS hc hm,
    not_singleOverlapCase_of_refutation H.one hD hS hc hm,
    not_zeroOverlapCase_of_refutation H.zero hD hS hc hm⟩

/-- **Size 17, minimum frequency two, given `HardRefutations`.**  No linear saturated
`Design 6` with 17 words has every label frequency at least two. -/
theorem minTwo_seventeen_impossible_of_hard (H : HardRefutations) {D : Design 6}
    (hD : Linear D) (hS : Saturated D) (hc : D.card = 17) (hm : ∀ x : Label 6, 2 ≤ freq D x) :
    False := by
  rcases minTwo_cases_after_twoGroups_of_hard H.refutedHard hD hS hc hm with h | h
  · exact not_singleOverlapCase_of_refutation H.one hD hS hc hm h
  · exact not_zeroOverlapCase_of_refutation H.zero hD hS hc hm h

#print axioms not_singleOverlapCase_of_refutation
#print axioms not_zeroOverlapCase_of_refutation
#print axioms minTwo_cases_three_four_five_impossible_of_hard
#print axioms minTwo_seventeen_impossible_of_hard

end LatinGap.Structure17
