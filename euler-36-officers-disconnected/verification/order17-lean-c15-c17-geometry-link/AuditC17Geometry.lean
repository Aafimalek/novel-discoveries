import C17Linked

namespace LatinGap.PairEncoding

example : Euler.Batch.C17.core.cnf.proof Sat.Clause.nil := Euler.Batch.C17.coreUnsat

example : C17Linked.coreFormula = Euler.Batch.C17.core.cnf := C17Linked.exactRawCore

example :
    ¬ ∃ v : Nat → Bool, ∀ c ∈ archiveAllUsedCNF [111, 1022, 2203, 3330],
      NumberedHolds v c :=
  C17Linked.noNumberedArchiveModel

example {D : Design 6} (lin : Linear D)
    (sat : Saturated D) (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (allused : ∀ (i j : Coord) (a b : Fin 6), i ≠ j →
      freq D (i, a) = 2 → freq D (j, b) = 2 → Used D (i, a) (j, b)) :
    ∃ cs ∈ remainingAllUsedDiagrams [[111, 1022, 2203, 3330]], ∃ v : Nat → Bool,
      ∀ c ∈ archiveAllUsedCNF cs, NumberedHolds v c :=
  C17Linked.allUsed_geometry_except_c17 lin sat size min allused

#print axioms Euler.Batch.C17.coreUnsat
#print axioms C17Linked.exactRawCore
#print axioms C17Linked.noNumberedArchiveModel
#print axioms C17Linked.allUsed_geometry_except_c17

end LatinGap.PairEncoding
