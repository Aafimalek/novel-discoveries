import Order17Indexed

namespace DegreeFiveOClique.Census

def pairPrefix : Program :=
  PairCNF.pairs.flatMap (fun (i,j) => basePair rawOps i j)

def degreePrefix (s : Nat) (degrees : Fin 4 → ℤ) : Program :=
  pairPrefix ++ (List.finRange 4).flatMap (nearAssertions rawOps s ⟨[],[],degrees⟩) ++
  (List.finRange 12).flatMap (farAssertions rawOps)

private theorem take_prefix (p q : Program) (n : Nat) (h : p.length = n) :
    (p ++ q).take n = p := by
  rw [← h, List.take_left]

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem take_pairs (s : Nat) (row : CaseRow) :
    (baseAssertions rawOps s row).take 272 = pairPrefix := by
  simp only [baseAssertions, List.append_assoc]
  exact take_prefix pairPrefix _ 272 (by decide +kernel)

theorem take_degrees (s : Nat) (row : CaseRow) :
    (baseAssertions rawOps s row).take 328 = degreePrefix s row.degrees := by
  let tail := ((List.finRange 17).filter (· != 0)).flatMap (anchorPins rawOps s) ++
    [rawOps.atMost (3 - (if s = 1 then 1 else 0) - rowFlags row).toNat (List.ofFn rawOps.flag)] ++
    (List.finRange 4).flatMap (insidePins rawOps row) ++
    (List.finRange 12).flatMap (columnPins rawOps s row true)
  have h : baseAssertions rawOps s row = degreePrefix s row.degrees ++ tail := by
    simp only [baseAssertions, degreePrefix, pairPrefix, tail, List.append_assoc]
    rfl
  rw [h]
  exact take_prefix _ _ _ (by rfl)

#print axioms take_pairs
#print axioms take_degrees

end DegreeFiveOClique.Census
