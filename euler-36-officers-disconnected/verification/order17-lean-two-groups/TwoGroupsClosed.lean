import TwoGroupsGeometry
import TGHiSameLinked
import TGHiCross1Linked
import TGHiCross2Linked
import TGLoSame0Linked
import TGLoCross10Linked
import TGLoCross20Linked
import TGLoSame2Linked
import TGLoCross12Linked
import TGLoCross22Linked

/-!
# Two-groups family: kernel-checked exclusion

Each `TG*Linked.noNumberedModel` is the kernel replay of a pure-RUP LRAT
refutation of a solver core of one corrected formula, identified with the
geometry-side core formula built leaf by leaf from membership in the Lean clause
list.  Together with `twoGroups_geometry_model` this excludes case 3 of the
size-17, degree-two split.
-/

namespace LatinGap.PairEncoding.Families.TwoGroupsClosed
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families

/-- None of the nine corrected two-groups formulas has a model. -/
theorem twoGroupsFormulas_unsat :
    ∀ F ∈ twoGroupsFormulas, ¬ ∃ v : ℕ → Bool, ∀ c ∈ F, NumberedHolds v c := by
  intro F hF
  simp only [twoGroupsFormulas, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with e | e | e | e | e | e | e | e | e
  · rw [e]; exact TGHiSameLinked.noNumberedModel
  · rw [e]; exact TGHiCross1Linked.noNumberedModel
  · rw [e]; exact TGHiCross2Linked.noNumberedModel
  · rw [e]; exact TGLoSame0Linked.noNumberedModel
  · rw [e]; exact TGLoCross10Linked.noNumberedModel
  · rw [e]; exact TGLoCross20Linked.noNumberedModel
  · rw [e]; exact TGLoSame2Linked.noNumberedModel
  · rw [e]; exact TGLoCross12Linked.noNumberedModel
  · rw [e]; exact TGLoCross22Linked.noNumberedModel

/-- **No size-17 design in the two-groups branch.**  A linear saturated design of
order six with 17 words and minimum label frequency two, in which no unused pair
of degree-two labels has two common used neighbours in one group, has no unused
degree-two pair `x, y` with a common used neighbour in each of two different
groups `k, l` (given the profile split, which always holds; see
`TwoGroupsJoin`). -/
theorem no_design_two_groups {D : Design 6} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x) (ov : SymNoTwo D)
    (x y : Label 6) (k l : Coord) (a b : Fin 6) (hxy : x.1 ≠ y.1) (unused : ¬ Used D x y)
    (fx : freq D x = 2) (fy : freq D y = 2) (kl : k ≠ l) (xk : x.1 ≠ k) (xl : x.1 ≠ l)
    (yk : y.1 ≠ k) (yl : y.1 ≠ l)
    (ha : Used D x (k, a) ∧ Used D y (k, a)) (hb : Used D x (l, b) ∧ Used D y (l, b))
    (prof : (∀ g, NoThreeLow D g) ∨ NoFourHigh D x.1 ∨ NoFourHigh D y.1 ∨
      NoFourHigh D k ∨ NoFourHigh D l) : False := by
  obtain ⟨F, hF, hm⟩ := twoGroups_geometry_model lin sat size min ov x y k l a b hxy unused fx fy
    kl xk xl yk yl ha hb prof
  exact twoGroupsFormulas_unsat F hF hm

#print axioms twoGroupsFormulas_unsat
#print axioms no_design_two_groups

end LatinGap.PairEncoding.Families.TwoGroupsClosed
