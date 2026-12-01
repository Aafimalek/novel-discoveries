import ArchiveClosure
import C15Linked
import C16Linked
import C17Linked

namespace LatinGap.PairEncoding.FinalFour
open AllUsedArchiveClosure

/-- The four final all-used diagrams (C14–C17) are excluded in one kernel
environment; only the thirteen earlier diagrams remain as hypotheses. -/
theorem allUsed_seventeen_of_earlier {D : Design 6} (lin : Linear D)
    (sat : Saturated D) (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (allused : ∀ (i j : Coord) (a b : Fin 6), i ≠ j →
      freq D (i, a) = 2 → freq D (j, b) = 2 → Used D (i, a) (j, b))
    (earlier : ∀ cs ∈ earlierThirteen, NoModel cs) : False :=
  impossible lin sat size min allused earlier
    C15Linked.noNumberedArchiveModel C16Linked.noNumberedArchiveModel
    C17Linked.noNumberedArchiveModel

#print axioms allUsed_seventeen_of_earlier

end LatinGap.PairEncoding.FinalFour
