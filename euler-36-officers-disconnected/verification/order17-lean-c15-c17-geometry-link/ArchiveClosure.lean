import C14Linked

namespace LatinGap.PairEncoding.AllUsedArchiveClosure

abbrev NoModel (codes : List Nat) : Prop :=
  ¬ ∃ v : Nat → Bool, ∀ c ∈ archiveAllUsedCNF codes, NumberedHolds v c

def c15 : List Nat := [111, 1012, 2203, 3310]
def c16 : List Nat := [111, 1012, 2203, 3320]
def c17 : List Nat := [111, 1022, 2203, 3330]

def finalFour : List (List Nat) := [C14Linked.codes, c15, c16, c17]

def earlierThirteen : List (List Nat) :=
  [[111, 1012, 1103, 1220], [111, 1012, 1103, 2220], [111, 1012, 1201, 1120],
   [111, 1012, 1201, 1320], [111, 1012, 1201, 2120], [111, 1012, 1201, 2320],
   [111, 1012, 1203, 1320], [111, 1012, 1203, 2120], [111, 1012, 1203, 2320],
   [111, 1012, 2201, 1220], [111, 1012, 2201, 1320], [111, 1012, 2201, 3120],
   [111, 1012, 2203, 2320]]

theorem complement : remainingAllUsedDiagrams finalFour = earlierThirteen := by
  decide +kernel

/-- Compose the checked C14 exclusion with separate numbered exclusions for
C15, C16 and C17. The remaining codes are the thirteen earlier cases. -/
theorem earlierModel {D : Design 6} (lin : Linear D)
    (sat : Saturated D) (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (allused : ∀ (i j : Coord) (a b : Fin 6), i ≠ j →
      freq D (i, a) = 2 → freq D (j, b) = 2 → Used D (i, a) (j, b))
    (h15 : NoModel c15) (h16 : NoModel c16) (h17 : NoModel c17) :
    ∃ cs ∈ earlierThirteen, ∃ v : Nat → Bool,
      ∀ c ∈ archiveAllUsedCNF cs, NumberedHolds v c := by
  rw [← complement]
  refine allUsed_geometry_only_remaining lin sat size min allused finalFour ?_
  intro cs hc
  simp only [finalFour, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact C14Linked.c14_no_numbered_archive_model
  · exact h15
  · exact h16
  · exact h17

/-- Once the thirteen earlier archives and the final four are supplied, the
size-seventeen all-used geometry case is impossible. -/
theorem impossible {D : Design 6} (lin : Linear D)
    (sat : Saturated D) (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (allused : ∀ (i j : Coord) (a b : Fin 6), i ≠ j →
      freq D (i, a) = 2 → freq D (j, b) = 2 → Used D (i, a) (j, b))
    (earlier : ∀ cs ∈ earlierThirteen, NoModel cs)
    (h15 : NoModel c15) (h16 : NoModel c16) (h17 : NoModel c17) : False := by
  obtain ⟨cs, hc, model⟩ := earlierModel lin sat size min allused h15 h16 h17
  exact earlier cs hc model

#print axioms complement
#print axioms earlierModel
#print axioms impossible

end LatinGap.PairEncoding.AllUsedArchiveClosure
