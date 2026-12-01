import S16M1TCOVERLinked
import S16M2TCOVERLinked
import SmallCard15

/-!
# No maximal partial arrangement of Euler's 36 officers has exactly 16 words

The minimum frequency is one or two (`min_freq_one_or_two`).

* Minimum one: `S16M1TCOVER.no_design` (coordinate-sorted normalization `SmallCoordSort`,
  matching, t5 and all-coordinate threshold clauses; the isolated all-frequency-3 cube uses
  the pinned words of `SmallIsoPin`).
* Minimum two: `S16M2TCOVER.no_design` (anchor symmetry `SmallAnchorSym`, min-highs
  `SmallMinHighs`, all-coordinate thresholds `SmallAllThr`; cases are group-0 frequency
  profiles, the profile (1,1,1,1) split by the anchor-neighbour labels).
Each cover refutes the base formula plus the negated cubes of the cases it imports.
-/

namespace LatinGap.Small

theorem card_ne_16 : ∀ D : Design 6, Linear D → Saturated D → D.card ≠ 16 := by
  intro D hL hS hC
  obtain ⟨m, hm, hmin, x, hx⟩ := min_freq_one_or_two hL hS (by omega)
  rcases hm with rfl | rfl
  · exact S16M1TCOVER.no_design hL hS hC hmin hx
  · exact S16M2TCOVER.no_design hL hS hC hmin hx

/-- With `sixteen_le`: every maximal partial arrangement has at least 17 words. -/
theorem seventeen_le : ∀ D : Design 6, Linear D → Saturated D → 17 ≤ D.card := by
  intro D hL hS
  have h16 := sixteen_le D hL hS
  have h := card_ne_16 D hL hS
  omega

end LatinGap.Small

#print axioms LatinGap.Small.card_ne_16
#print axioms LatinGap.Small.seventeen_le
