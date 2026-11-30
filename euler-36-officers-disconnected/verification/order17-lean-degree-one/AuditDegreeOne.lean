import SeventeenAfterDegreeOne

/-! Import audit: the exact statements, restated from scratch. -/

open LatinGap LatinGap.PairEncoding LatinGap.Structure17

theorem audit_no_freq_one :
    ∀ {D : Design 6}, Linear D → Saturated D → D.card = 17 → ¬ ∃ x : Label 6, freq D x = 1 :=
  @LatinGap.PairEncoding.DegreeOne.no_freq_one

theorem audit_seventeen_cases :
    ∀ {D : Design 6}, Linear D → Saturated D → D.card = 17 →
      TwoGroupsCase D ∨ SingleOverlapCase D ∨ ZeroOverlapCase D :=
  @LatinGap.Structure17.seventeen_cases_after_degree_one

#print axioms audit_no_freq_one
#print axioms audit_seventeen_cases
