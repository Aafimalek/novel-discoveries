import Order17DegreeSignals

open CaseCNF.RawCircuit

namespace DegreeFiveOClique.Census

def strongTests : List TestIndex :=
  (List.finRange 17).flatMap fun v => [false,true].flatMap fun incoming =>
    [2,3,4].map fun k => (false,incoming,v,k)

def strongAt (o : BaseOps α) (d : Tests α) (s : Nat) (row : CaseRow) (v : Fin 17) :=
  let tv : ℤ := 6 - ((s : ℤ)-2)^2 - 2 * rowFlags row
  let prod := productive o d v
  o.atLeast 6 prod :: (List.range ((tv + 2).toNat / 2)).map fun k =>
    o.implies (o.atLeast k (List.ofFn o.flag)) (o.atMost (6+tv-2*(k : ℤ)).toNat prod)

def strongExtra (o : BaseOps α) (d : Tests α) (s : Nat) (row : CaseRow) :=
  ((List.finRange 17).filter (· != 0)).flatMap (strongAt o d s row)

def strongProgram (s : Nat) (row : CaseRow) :=
  baseAssertions rawOps s row ++ strongTests.map defineTest ++ strongExtra rawOps rawTests s row

def strongCNF (s : Nat) (row : CaseRow) := compile (strongProgram s row)

theorem strongExtra_rel (B s row) : List.Forall₂ (Agrees B)
    (strongExtra rawOps rawTests s row) (strongExtra (graphOps B) (degreeTest B) s row) := by
  unfold strongExtra
  apply flat_rel
  intro v
  unfold strongAt
  relateBaseOps <;> exact productive_rel B v

theorem strongExtra_true {B s row} (h : Oclique B) (hs : s = 1 ∨ s = 2) (p : PinnedRow B s row)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    ∀ x ∈ strongExtra (graphOps B) (degreeTest B) s row, x = true := by
  intro x hx
  obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp hx
  have hn : v ≠ 0 := by simpa using (List.mem_filter.mp hv).2
  obtain ⟨⟨lo,hi⟩,_⟩ := productivity_bounds h hs p hd hn
  have flags : ((List.ofFn (graphOps B).flag).countP id : ℤ) = exteriorFlags B := flag_count _
  simp only [strongAt,productive_eq,List.mem_cons,List.mem_map] at hx
  rcases hx with rfl | ⟨k,_,rfl⟩
  · change decide (6 ≤ (productivityBits B v).countP id) = true
    rw [decide_eq_true_eq]
    omega
  · change (!decide (k ≤ (List.ofFn (graphOps B).flag).countP id) ||
      decide ((productivityBits B v).countP id ≤
        (6 + (6 - ((s : ℤ)-2)^2 - 2 * rowFlags row) - 2*(k : ℤ)).toNat)) = true
    simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    omega

/-- Satisfiability of the strengthened search formula, including all
102 shared semidegree tests and the conditional productivity bounds. -/
theorem strongCNF_sat {B s row} (h : Oclique B) (hs : s = 1 ∨ s = 2) (p : PinnedRow B s row)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) : ∃ a, (strongCNF s row).Sat a :=
  compile_with_tests h s row strongTests (strongExtra_rel B s row)
    (strongExtra_true h hs p hd) (baseAssertions_true h hs p hd)

#print axioms strongCNF_sat

end DegreeFiveOClique.Census
