import TwoGroupsGeometry
import TGLoSame2Linked
import TGLoCross12Linked
import TGLoCross22Linked

/-!
# Two-groups family: exclusion given the six remaining refutations

The three low-profile formulas with `ax = .two` are refuted in the kernel
(`TG*2Linked.noNumberedModel`).  The other six corrected formulas are UNSAT by
`lrat-check`-verified pure-RUP LRAT certificates (see the README), whose kernel
replay is not yet available, so their unsatisfiability is an explicit hypothesis
`RefutedHard` here.
-/

namespace LatinGap.PairEncoding.Families.TwoGroupsConditional
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families

/-- `F` has no Boolean model. -/
def Refuted (F : List (List ℤ)) : Prop :=
  ¬ ∃ v : ℕ → Bool, ∀ c ∈ F, NumberedHolds v c

/-- The six corrected two-groups formulas whose kernel refutation is still missing. -/
def RefutedHard : Prop :=
  Refuted (highCNF .same) ∧ Refuted (highCNF .cross1) ∧ Refuted (highCNF .cross2) ∧
    Refuted (lowCNF .same .zero) ∧ Refuted (lowCNF .cross1 .zero) ∧
    Refuted (lowCNF .cross2 .zero)

/-- Given the six hard refutations, none of the nine corrected formulas has a model. -/
theorem twoGroupsFormulas_unsat_of_hard (hard : RefutedHard) :
    ∀ F ∈ twoGroupsFormulas, ¬ ∃ v : ℕ → Bool, ∀ c ∈ F, NumberedHolds v c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hard
  intro F hF
  simp only [twoGroupsFormulas, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with e | e | e | e | e | e | e | e | e
  · rw [e]; exact h1
  · rw [e]; exact h2
  · rw [e]; exact h3
  · rw [e]; exact h4
  · rw [e]; exact h5
  · rw [e]; exact h6
  · rw [e]; exact TGLoSame2Linked.noNumberedModel
  · rw [e]; exact TGLoCross12Linked.noNumberedModel
  · rw [e]; exact TGLoCross22Linked.noNumberedModel

/-- **Two-groups branch, conditional on the six hard refutations.**  Same statement as
`TwoGroupsClosed.no_design_two_groups` with `RefutedHard` as an extra hypothesis. -/
theorem no_design_two_groups_of_hard (hard : RefutedHard) {D : Design 6} (lin : Linear D)
    (sat : Saturated D) (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (ov : SymNoTwo D) (x y : Label 6) (k l : Coord) (a b : Fin 6) (hxy : x.1 ≠ y.1)
    (unused : ¬ Used D x y) (fx : freq D x = 2) (fy : freq D y = 2) (kl : k ≠ l)
    (xk : x.1 ≠ k) (xl : x.1 ≠ l) (yk : y.1 ≠ k) (yl : y.1 ≠ l)
    (ha : Used D x (k, a) ∧ Used D y (k, a)) (hb : Used D x (l, b) ∧ Used D y (l, b))
    (prof : (∀ g, NoThreeLow D g) ∨ NoFourHigh D x.1 ∨ NoFourHigh D y.1 ∨
      NoFourHigh D k ∨ NoFourHigh D l) : False := by
  obtain ⟨F, hF, hm⟩ := twoGroups_geometry_model lin sat size min ov x y k l a b hxy unused fx fy
    kl xk xl yk yl ha hb prof
  exact twoGroupsFormulas_unsat_of_hard hard F hF hm

#print axioms twoGroupsFormulas_unsat_of_hard
#print axioms no_design_two_groups_of_hard

end LatinGap.PairEncoding.Families.TwoGroupsConditional
