import S16M1COVERLinked
import S16M2COVERLinked
import SmallCard15

/-!
# No maximal partial arrangement of Euler's 36 officers has exactly 16 words

The minimum frequency is one or two (`min_freq_one_or_two`).

* Minimum one: `S16M1COVER.no_design` (coordinate-sorted normalization `SmallCoordSort`,
  matching and t5 clauses; the cover formula refutes the base formula plus the negated
  cubes of the cases it imports).
* Minimum two: `S16M2COVER.no_design` (anchor-symmetry normalization `SmallAnchorSym`;
  cases are the group-0 frequency profiles).
-/

namespace LatinGap.Small

theorem card_ne_16 : ∀ D : Design 6, Linear D → Saturated D → D.card ≠ 16 := by
  intro D hL hS hC
  obtain ⟨m, hm, hmin, x, hx⟩ := min_freq_one_or_two hL hS (by omega)
  rcases hm with rfl | rfl
  · exact S16M1COVER.no_design hL hS hC hmin hx
  · exact S16M2COVER.no_design hL hS hC hmin hx

/-- With `sixteen_le`: every maximal partial arrangement has at least 17 words. -/
theorem seventeen_le : ∀ D : Design 6, Linear D → Saturated D → 17 ≤ D.card := by
  intro D hL hS
  have h16 := sixteen_le D hL hS
  have h := card_ne_16 D hL hS
  omega

end LatinGap.Small

#print axioms LatinGap.Small.card_ne_16
#print axioms LatinGap.Small.seventeen_le
