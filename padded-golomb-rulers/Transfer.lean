import Std

namespace PaddedRuler

/-- The full-word large-distance bound suffices after allowing the cut and the extra hole.
n is the full-word distance count; extended uses the doubled inter-row estimate. -/
theorem longDistanceMargin (h d n : Nat) (hh : 216 ≤ h)
    (hr : (200*h ≤ d ∧ 3*n ≤ 2*d+182*(h+1)) ∨
          (432*h ≤ d ∧ 3*n ≤ 2*d+278*(h+1))) :
    n + 3*(d/h+2) + 4 < d := by
  have hm : (d/h)*216 ≤ d := Nat.le_trans
    (Nat.mul_le_mul_left (d/h) hh) (Nat.div_mul_le_self d h)
  rcases hr with ⟨hd, hc⟩ | ⟨hd, hc⟩ <;> omega

/-- After discarding short midpoints, the local budgets suffice for both caps. -/
theorem deletionBudgets (d load extra : Nat)
    (cases : (load < d ∧ extra ≤ 1) ∨ (load+3 < d ∧ extra ≤ 4)) :
    load < d ∧ load+extra ≤ d := by omega

#print axioms longDistanceMargin
#print axioms deletionBudgets
end PaddedRuler
