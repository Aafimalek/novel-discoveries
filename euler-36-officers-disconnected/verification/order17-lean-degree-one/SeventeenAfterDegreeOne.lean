import DegOneMain
import MinTwoAfterQ2

/-!
# Size 17 after the degree-one exclusion

Joins `DegreeOne.no_freq_one` (no label of frequency one at size 17) with the
degree dichotomy and the degree-two case split after case 2
(`Structure17.minTwo_cases_after_q2`): every linear saturated `Design 6` with
17 words lies in one of the cases 3–5.
-/

namespace LatinGap.Structure17
open LatinGap LatinGap.PairEncoding

/-- At size 17 the minimum frequency is two. -/
theorem seventeen_min_two {D : Design 6} (hD : Linear D) (hS : Saturated D) (hc : D.card = 17) :
    ∀ x : Label 6, 2 ≤ freq D x := by
  rcases seventeen_degree_dichotomy hD hS hc with ⟨-, hone⟩ | ⟨hm, -⟩
  · exact absurd hone (DegreeOne.no_freq_one hD hS hc)
  · exact hm

/-- **Size 17.** Only cases 3–5 (two groups, single overlap, zero overlap) remain. -/
theorem seventeen_cases_after_degree_one {D : Design 6} (hD : Linear D) (hS : Saturated D)
    (hc : D.card = 17) : TwoGroupsCase D ∨ SingleOverlapCase D ∨ ZeroOverlapCase D :=
  minTwo_cases_after_q2 hD hS hc (seventeen_min_two hD hS hc)

#print axioms seventeen_min_two
#print axioms seventeen_cases_after_degree_one

end LatinGap.Structure17
