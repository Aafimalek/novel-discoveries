import EulerMinTwoCaseSplit
import AllUsedComplete

namespace LatinGap.Structure17
open LatinGap LatinGap.PairEncoding

/-- Case 1 of the degree-two split (all low pairs used) is impossible at size 17. -/
theorem not_allUsedCase {D : Design 6} (hD : Linear D) (hS : Saturated D)
    (hc : D.card = 17) (hm : ∀ x : Label 6, 2 ≤ freq D x) : ¬ AllUsedCase D := by
  intro h
  exact AllUsedComplete.allUsed_seventeen_impossible hD hS hc hm
    (fun i j a b hij ha hb => h.1 (i, a) (j, b) hij ha hb)

/-- Every size-17 linear saturated design of minimum frequency two lies in one of
the four remaining degree-two cases. -/
theorem minTwo_remaining_cases {D : Design 6} (hD : Linear D) (hS : Saturated D)
    (hc : D.card = 17) (hm : ∀ x : Label 6, 2 ≤ freq D x) :
    TwoNeighborsCase D ∨ TwoGroupsCase D ∨ SingleOverlapCase D ∨ ZeroOverlapCase D := by
  rcases minTwo_case_split hD hS hc hm with h | h
  · exact absurd h (not_allUsedCase hD hS hc hm)
  · exact h

#print axioms not_allUsedCase
#print axioms minTwo_remaining_cases

end LatinGap.Structure17
