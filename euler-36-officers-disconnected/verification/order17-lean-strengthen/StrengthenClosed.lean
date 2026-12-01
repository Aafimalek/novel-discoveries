import StrengthenGeometry
import XHiSameLinked
import XHiCross1Linked
import XHiCross2Linked
import XLoSame0Linked
import XLoCross10Linked
import XLoCross20Linked
import XLoSame2Linked
import XLoCross12Linked
import XLoCross22Linked
import XOneLinked
import XZeroLinked

/-!
# Cases 3, 4 and 5 of the size-17 split, kernel-checked

Each `X*Linked.noNumberedModel` is the kernel replay of a pure-RUP LRAT refutation of a
solver core of `withExtra F` (a corrected formula `F` plus the all-group degree rows),
identified row by row with membership in the Lean clause list.  With the geometry
theorems of `StrengthenGeometry` this excludes the two-groups, single-overlap and
zero-overlap branches with no hypothesis left.
-/

namespace LatinGap.PairEncoding.Strengthen
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families

/-- None of the nine strengthened two-groups formulas has a model. -/
theorem twoGroupsX_unsat :
    ∀ F ∈ twoGroupsFormulas, ¬ ∃ v : ℕ → Bool, ∀ c ∈ withExtra F, NumberedHolds v c := by
  intro F hF
  simp only [twoGroupsFormulas, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with e | e | e | e | e | e | e | e | e
  · rw [e]; exact XHiSameLinked.noNumberedModel
  · rw [e]; exact XHiCross1Linked.noNumberedModel
  · rw [e]; exact XHiCross2Linked.noNumberedModel
  · rw [e]; exact XLoSame0Linked.noNumberedModel
  · rw [e]; exact XLoCross10Linked.noNumberedModel
  · rw [e]; exact XLoCross20Linked.noNumberedModel
  · rw [e]; exact XLoSame2Linked.noNumberedModel
  · rw [e]; exact XLoCross12Linked.noNumberedModel
  · rw [e]; exact XLoCross22Linked.noNumberedModel

/-- **Case 3 (two groups) is empty.**  Same statement as
`TwoGroupsClosed.no_design_two_groups`. -/
theorem no_design_two_groups {D : Design 6} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x) (ov : SymNoTwo D)
    (x y : Label 6) (k l : Coord) (a b : Fin 6) (hxy : x.1 ≠ y.1) (unused : ¬ Used D x y)
    (fx : freq D x = 2) (fy : freq D y = 2) (kl : k ≠ l) (xk : x.1 ≠ k) (xl : x.1 ≠ l)
    (yk : y.1 ≠ k) (yl : y.1 ≠ l)
    (ha : Used D x (k, a) ∧ Used D y (k, a)) (hb : Used D x (l, b) ∧ Used D y (l, b))
    (prof : (∀ g, NoThreeLow D g) ∨ NoFourHigh D x.1 ∨ NoFourHigh D y.1 ∨
      NoFourHigh D k ∨ NoFourHigh D l) : False := by
  obtain ⟨F, hF, hm⟩ := twoGroupsX_geometry_model lin sat size min ov x y k l a b hxy unused fx
    fy kl xk xl yk yl ha hb prof
  exact twoGroupsX_unsat F hF hm

/-- **Case 4 (single overlap) is empty.**  Same hypotheses as `one_geometry_model`. -/
theorem no_design_single_overlap {D : Design 6} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (h1 : NoTwoOnOneSide D) (h2 : NoTwoSides D)
    (hone : ∃ (p : PairKey 6) (k : Coord) (a : Fin 6), UnusedLow D p ∧ Overlap D p k a) :
    False :=
  XOneLinked.noNumberedModel (oneX_geometry_model lin sat size min h1 h2 hone)

/-- **Case 5 (zero overlap) is empty.**  Same hypotheses as `zero_geometry_model`. -/
theorem no_design_zero_overlap {D : Design 6} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (hno : NoOverlap D) (hlow : ∃ p : PairKey 6, UnusedLow D p) : False :=
  XZeroLinked.noNumberedModel (zeroX_geometry_model lin sat size min hno hlow)

#print axioms twoGroupsX_unsat
#print axioms no_design_two_groups
#print axioms no_design_single_overlap
#print axioms no_design_zero_overlap

end LatinGap.PairEncoding.Strengthen
