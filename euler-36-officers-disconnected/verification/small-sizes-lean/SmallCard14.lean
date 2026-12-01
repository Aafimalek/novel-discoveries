import S14M1Linked
import S14M2Linked
import SmallMinFreq

/-!
# No maximal partial arrangement of Euler's 36 officers has exactly 14 words

The minimum frequency is one or two (`min_freq_one_or_two`); each case is excluded by a
kernel-replayed refutation of a formula whose clauses the checker of `SmallSemantics`
accepts (`S14M1.no_design`, `S14M2.no_design`).
-/

namespace LatinGap.Small

theorem card_ne_14 : ∀ D : Design 6, Linear D → Saturated D → D.card ≠ 14 := by
  intro D hL hS hC
  obtain ⟨m, hm, hmin, x, hx⟩ := min_freq_one_or_two hL hS (by omega)
  rcases hm with rfl | rfl
  · exact S14M1.no_design hL hS hC hmin hx
  · exact S14M2.no_design hL hS hC hmin hx

/-- With `six_lower_bound`: every maximal partial arrangement has at least 15 words. -/
theorem fifteen_le : ∀ D : Design 6, Linear D → Saturated D → 15 ≤ D.card := by
  intro D hL hS
  have h14 := six_lower_bound hL hS
  have h := card_ne_14 D hL hS
  omega

end LatinGap.Small

#print axioms LatinGap.Small.card_ne_14
#print axioms LatinGap.Small.fifteen_le
