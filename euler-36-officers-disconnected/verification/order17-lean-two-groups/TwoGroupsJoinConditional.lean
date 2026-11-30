import MinTwoAfterQ2
import TwoGroupsConditional

/-!
# Case 3 of the size-17, degree-two split, joined conditionally

`not_twoGroupsCase_of_hard`: given `RefutedHard` (the six corrected formulas without a
kernel refutation yet), `TwoGroupsCase D` is impossible at size 17.
`minTwo_cases_after_twoGroups_of_hard`: with `minTwo_cases_after_q2`, only the
single-overlap and zero-overlap cases remain.
-/

namespace LatinGap.Structure17
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families
open LatinGap.PairEncoding.Families.TwoGroupsConditional (RefutedHard)

/-- Case 3 is impossible at size 17, given the six hard refutations. -/
theorem not_twoGroupsCase_of_hard (hard : RefutedHard) {D : Design 6} (hD : Linear D)
    (hS : Saturated D) (hc : D.card = 17) (hm : ∀ x : Label 6, 2 ≤ freq D x) :
    ¬ TwoGroupsCase D := by
  rintro ⟨hno, x, y, k, l, a, b, hp, xk, xl, yk, yl, kl, ha, hb, -, -, hprof⟩
  have ov : SymNoTwo D := fun x' y' g c d hxy hu hx hy cd u1 v1 u2 v2 =>
    hno ⟨x', y', g, c, d, ⟨hxy, hx, hy, hu⟩, cd, ⟨u1, v1⟩, ⟨u2, v2⟩⟩
  obtain ⟨hxy, fx, fy, hu⟩ := hp
  have prof : (∀ g, NoThreeLow D g) ∨ NoFourHigh D x.1 ∨ NoFourHigh D y.1 ∨
      NoFourHigh D k ∨ NoFourHigh D l := by
    rcases hprof with h | ⟨g, hg, h3⟩ | ⟨-, g, gx, gy, h3⟩
    · exact Or.inl fun g => noThreeLow_of_card (h g)
    · rcases hg with rfl | rfl
      · exact Or.inr (Or.inl (noFourHigh_of_card h3))
      · exact Or.inr (Or.inr (Or.inl (noFourHigh_of_card h3)))
    · have key : ∀ p q r s t : Coord, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
          t ≠ p → t ≠ q → t = r ∨ t = s := by decide +kernel
      rcases key x.1 y.1 k l g hxy xk xl yk yl kl gx gy with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl (noFourHigh_of_card h3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (noFourHigh_of_card h3))))
  exact TwoGroupsConditional.no_design_two_groups_of_hard hard hD hS hc hm ov x y k l a b hxy hu
    fx fy kl xk xl yk yl ha hb prof

/-- At size 17 with minimum frequency two, given the six hard refutations, only cases 4
and 5 remain. -/
theorem minTwo_cases_after_twoGroups_of_hard (hard : RefutedHard) {D : Design 6}
    (hD : Linear D) (hS : Saturated D) (hc : D.card = 17) (hm : ∀ x : Label 6, 2 ≤ freq D x) :
    SingleOverlapCase D ∨ ZeroOverlapCase D := by
  rcases minTwo_cases_after_q2 hD hS hc hm with h | h
  · exact absurd h (not_twoGroupsCase_of_hard hard hD hS hc hm)
  · exact h

#print axioms not_twoGroupsCase_of_hard
#print axioms minTwo_cases_after_twoGroups_of_hard

end LatinGap.Structure17
