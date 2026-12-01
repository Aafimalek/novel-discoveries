import SeventeenClosed
import SmallCard16

/-!
# Every maximal partial arrangement of Euler's 36 officers has at least 18 words

`LatinGap.Small.seventeen_le` (sizes up to 16 excluded) and `Strengthen17.card_ne_17`.
-/

namespace LatinGap.Strengthen17

/-- **Lower bound 18.** Every linear saturated design of order six has at least 18 words. -/
theorem eighteen_le : ∀ D : Design 6, Linear D → Saturated D → 18 ≤ D.card := by
  intro D hL hS
  have h17 := LatinGap.Small.seventeen_le D hL hS
  have h := card_ne_17 D hL hS
  omega

#print axioms eighteen_le

end LatinGap.Strengthen17
