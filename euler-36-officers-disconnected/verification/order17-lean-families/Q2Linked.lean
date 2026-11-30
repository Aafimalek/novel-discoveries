import Q2GeometryCore
import Q2KernelTerminal

/-!
# Two common neighbors in one group: kernel-checked exclusion

`Euler.Families.Q2.coreUnsat` is the kernel replay of the LRAT refutation of the
ordered core `q2it.r1.sorted.cnf` (13,843 rows of the exact `q2` CNF).
`Q2GeometryCore.coreFormula` is the same formula built from the geometry side,
leaf by leaf, each leaf justified by membership in `q2CNF`.
-/

namespace LatinGap.PairEncoding.Families.Q2Linked
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families

theorem exactRawCore : coreFormula = Euler.Families.Q2.core.cnf := by
  rfl

theorem noNumberedModel : ¬ ∃ v : Nat → Bool, ∀ c ∈ q2CNF, NumberedHolds v c := by
  apply noModel_of_core
  rw [exactRawCore]
  exact Euler.Families.Q2.coreUnsat

/-- **No size-17 design in the two-neighbors-in-one-group branch.**
A linear saturated design of order six with 17 words and minimum label frequency
two cannot have an unused pair of degree-two labels with two distinct common
used neighbors in one other group. -/
theorem no_design_two_neighbors_one_group {D : Design 6} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (hq2 : ∃ (p : PairKey 6) (k : Coord) (a b : Fin 6),
      UnusedLow D p ∧ a ≠ b ∧ Overlap D p k a ∧ Overlap D p k b) : False :=
  noNumberedModel (q2_geometry_model lin sat size min hq2)

#print axioms exactRawCore
#print axioms noNumberedModel
#print axioms no_design_two_neighbors_one_group

end LatinGap.PairEncoding.Families.Q2Linked
