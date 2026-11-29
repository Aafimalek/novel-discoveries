import C15Linked

namespace LatinGap.PairEncoding

example : C15Linked.coreFormula = Euler.Batch.C15.core.cnf := C15Linked.exactRawCore

example :
    ¬ ∃ v : Nat → Bool, ∀ c ∈ archiveAllUsedCNF [111, 1012, 2203, 3310],
      NumberedHolds v c :=
  C15Linked.noNumberedArchiveModel

example {D : Design 6} (lin : Linear D)
    (sat : Saturated D) (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (allused : ∀ (i j : Coord) (a b : Fin 6), i ≠ j →
      freq D (i, a) = 2 → freq D (j, b) = 2 → Used D (i, a) (j, b)) :
    ∃ cs ∈ remainingAllUsedDiagrams [[111, 1012, 2203, 3310]], ∃ v : Nat → Bool,
      ∀ c ∈ archiveAllUsedCNF cs, NumberedHolds v c :=
  C15Linked.allUsed_geometry_except_c15 lin sat size min allused

#print axioms C15Linked.exactRawCore
#print axioms C15Linked.noNumberedArchiveModel
#print axioms C15Linked.allUsed_geometry_except_c15

end LatinGap.PairEncoding
