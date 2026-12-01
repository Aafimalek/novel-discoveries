import S15M1Linked
import S15M2Linked
import SmallCard14

/-!
# No maximal partial arrangement of Euler's 36 officers has exactly 15 words

The minimum frequency is one or two (`min_freq_one_or_two`); each case is excluded by a
kernel-replayed refutation of a formula whose clauses the checkers of `SmallSemantics`
and `SmallMatchLink` accept (`S15M1.no_design`, `S15M2.no_design`).
-/

namespace LatinGap.Small

theorem card_ne_15 : ∀ D : Design 6, Linear D → Saturated D → D.card ≠ 15 := by
  intro D hL hS hC
  obtain ⟨m, hm, hmin, x, hx⟩ := min_freq_one_or_two hL hS (by omega)
  rcases hm with rfl | rfl
  · exact S15M1.no_design hL hS hC hmin hx
  · exact S15M2.no_design hL hS hC hmin hx

/-- With `fifteen_le`: every maximal partial arrangement has at least 16 words. -/
theorem sixteen_le : ∀ D : Design 6, Linear D → Saturated D → 16 ≤ D.card := by
  intro D hL hS
  have h15 := fifteen_le D hL hS
  have h := card_ne_15 D hL hS
  omega

end LatinGap.Small

#print axioms LatinGap.Small.card_ne_15
#print axioms LatinGap.Small.sixteen_le
