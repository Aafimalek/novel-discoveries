import MinimumEighteen
import EulerOfficers

/-!
# Audit: the minimum maximal partial arrangement of Euler's 36 officers is 18

One environment holds the lower bound `Strengthen17.eighteen_le` and the witness
`EulerOfficers.exists_maximal_eighteen`. The `#print` commands put the definitions the
theorem is about into the build log, so they can be compared with `LatinGap.lean`.
-/

open LatinGap

#print LatinGap.Word
#print LatinGap.Design
#print LatinGap.Linear
#print LatinGap.Used
#print LatinGap.Saturated

/-- **Euler's 36 officers.** 18 is the least size of a maximal partial arrangement:
a linear saturated design of order six with 18 words exists, and none is smaller. -/
theorem euler_officers_minimum :
    IsLeast {n : ℕ | ∃ D : Design 6, Linear D ∧ Saturated D ∧ D.card = n} 18 := by
  refine ⟨EulerOfficers.exists_maximal_eighteen, ?_⟩
  rintro n ⟨D, hL, hS, rfl⟩
  exact Strengthen17.eighteen_le D hL hS

#print axioms euler_officers_minimum
