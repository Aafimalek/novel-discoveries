import C16Linked

namespace LatinGap.PairEncoding

example : C16Linked.coreFormula = Euler.Batch.C16.core.cnf := C16Linked.exactRawCore

example :
    ¬ ∃ v : Nat → Bool, ∀ c ∈ archiveAllUsedCNF [111, 1012, 2203, 3320],
      NumberedHolds v c :=
  C16Linked.noNumberedArchiveModel

example {D : Design 6} (lin : Linear D)
    (sat : Saturated D) (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (allused : ∀ (i j : Coord) (a b : Fin 6), i ≠ j →
      freq D (i, a) = 2 → freq D (j, b) = 2 → Used D (i, a) (j, b)) :
    ∃ cs ∈ remainingAllUsedDiagrams [[111, 1012, 2203, 3320]], ∃ v : Nat → Bool,
      ∀ c ∈ archiveAllUsedCNF cs, NumberedHolds v c :=
  C16Linked.allUsed_geometry_except_c16 lin sat size min allused

#print axioms C16Linked.exactRawCore
#print axioms C16Linked.noNumberedArchiveModel
#print axioms C16Linked.allUsed_geometry_except_c16

end LatinGap.PairEncoding
