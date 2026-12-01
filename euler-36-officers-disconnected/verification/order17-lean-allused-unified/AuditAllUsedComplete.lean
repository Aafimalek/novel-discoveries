import AllUsedComplete

open LatinGap LatinGap.PairEncoding

/-- Exact restatement: no linear, saturated `Design 6` of size 17 with minimum
frequency two uses every pair of degree-two labels in distinct coordinates. -/
example : ∀ {D : Design 6}, Linear D → Saturated D → D.card = 17 →
    (∀ x : Label 6, 2 ≤ freq D x) →
    (∀ (i j : Coord) (a b : Fin 6), i ≠ j →
      freq D (i, a) = 2 → freq D (j, b) = 2 → Used D (i, a) (j, b)) → False :=
  fun lin sat size min allused =>
    AllUsedComplete.allUsed_seventeen_impossible lin sat size min allused

#check @AllUsedComplete.allUsed_seventeen_impossible
#print axioms AllUsedComplete.allUsed_seventeen_impossible
#print axioms AllUsedComplete.earlier_noModel
