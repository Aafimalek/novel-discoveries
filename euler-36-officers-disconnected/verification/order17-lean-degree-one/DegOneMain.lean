import DOneLinked

/-!
# Size 17 has no label of frequency one

`noModel_root` composes the refuted leaves of the case tree `tree.json`
with `noModel_split`; `no_freq_one` combines it with the geometry: every
linear saturated `Design 6` of size 17 with a frequency-one label yields a
model of `degOneCNF []`.
-/

namespace LatinGap.PairEncoding.DegreeOne
open LatinGap LatinGap.PairEncoding

theorem noModel_root : ¬ ∃ v : ℕ → Bool, ∀ c ∈ degOneCNF [], NumberedHolds v c :=
  DOneLinked.noModel

/-- Every size-17 design with a frequency-one label gives a model of `degOneCNF []`. -/
theorem model_of_freq_one {D : Design 6} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) {x : Label 6} (hx : freq D x = 1) :
    ∃ v : ℕ → Bool, ∀ c ∈ degOneCNF [], NumberedHolds v c := by
  obtain ⟨G, hG⟩ := sorted_exists lin sat size hx
  obtain ⟨v, core, deg, supp, count, excess⟩ := common_model hG.lin hG.sat hG.card hG.pos
  exact ⟨v, degOneCNF_holds hG [] v core deg supp count excess (by simp)⟩

/-- **Size 17, degree one.** No linear saturated order-six design with 17 words
has a label of frequency one. -/
theorem no_freq_one {D : Design 6} (lin : Linear D) (sat : Saturated D) (size : D.card = 17) :
    ¬ ∃ x : Label 6, freq D x = 1 := by
  rintro ⟨x, hx⟩
  exact noModel_root (model_of_freq_one lin sat size hx)

#print axioms noModel_root
#print axioms model_of_freq_one
#print axioms no_freq_one

end LatinGap.PairEncoding.DegreeOne
