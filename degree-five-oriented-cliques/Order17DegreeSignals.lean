import Order17BaseCNF
import Order17Productivity
import RawDefinitions

open CaseCNF.RawCircuit

namespace DegreeFiveOClique.Census

abbrev Tests (α : Type) := Bool → Bool → Fin 17 → Nat → α
abbrev TestIndex := Bool × Bool × Fin 17 × Nat

def rawTests : Tests (Signal Input) := fun eq incoming v k =>
  CaseCNF.RawCircuit.recall (Input.degree eq incoming v k)

def defineTest (x : TestIndex) : Signal Input :=
  let (eq, incoming, v, k) := x
  let bits := if incoming then inList rawOps v else outList rawOps v
  remember (Input.degree eq incoming v k)
    (if eq then rawOps.exactly k bits else rawOps.atLeast k bits)

theorem test_rel (B eq incoming v k) :
    Agrees B (rawTests eq incoming v k) (degreeTest B eq incoming v k) :=
  recall_correct (g := graphInput B) (v := degreeTest B eq incoming v k)
    (key := Input.degree eq incoming v k) (fun _ => rfl)

theorem defineTest_rel {B} (h : Oclique B) (x : TestIndex) : Agrees B (defineTest x) true := by
  obtain ⟨eq,incoming,v,k⟩ := x
  simp only [defineTest]
  apply remember_correct (key := Input.degree eq incoming v k) (g := graphInput B)
    (v := degreeTest B eq incoming v k) (fun _ => rfl)
  have outc : ((outList (graphOps B) v).countP id : ℤ) = outD B v :=
    semidegreeBits_count (B v) v (h.1 v)
  have inc : ((inList (graphOps B) v).countP id : ℤ) = inD B v :=
    semidegreeBits_count (fun w => B w v) v (h.1 v)
  have hout : List.Forall₂ (Agrees B) (outList rawOps v) (outList (graphOps B) v) := by
    unfold outList
    relateBaseOps
  have hin : List.Forall₂ (Agrees B) (inList rawOps v) (inList (graphOps B) v) := by
    unfold inList
    relateBaseOps
  have heq (bits : List Bool) (d : ℤ) (hc : (bits.countP id : ℤ) = d) :
      (graphOps B).exactly k bits = decide (d = (k : ℤ)) ∧
      (graphOps B).atLeast k bits = decide ((k : ℤ) ≤ d) := by
    subst d
    simp [graphOps]
  obtain ⟨eo,go⟩ := heq _ _ outc
  obtain ⟨ei,gi⟩ := heq _ _ inc
  cases eq <;> cases incoming <;> simp only [degreeTest,Bool.false_eq_true,if_false,if_true]
  · rw [←go]; exact ge_rel k hout
  · rw [←gi]; exact ge_rel k hin
  · rw [←eo]; exact exact_rel k hout
  · rw [←ei]; exact exact_rel k hin

def productive (o : BaseOps α) (d : Tests α) (v : Fin 17) :=
  let others := (List.finRange 17).filter (· != v)
  (others.flatMap fun w => [2,3,4].map fun k => o.all [o.arc v w, d false false w k]) ++
  (others.flatMap fun w => [2,3,4].map fun k => o.all [o.arc w v, d false true w k])

theorem productive_rel (B v) : List.Forall₂ (Agrees B)
    (productive rawOps rawTests v) (productive (graphOps B) (degreeTest B) v) := by
  unfold productive
  relateBaseOps <;> exact test_rel _ _ _ _ _

theorem productive_eq (B v) :
    productive (graphOps B) (degreeTest B) v = productivityBits B v := by
  simp [productive,productivityBits,graphOps,degreeTest]

theorem compile_with_tests {B} (h : Oclique B) (s row) (indices : List TestIndex)
    {xs vs} (hr : List.Forall₂ (Agrees B) xs vs) (hb : ∀ x ∈ vs, x = true)
    (ok : ∀ x ∈ baseAssertions (graphOps B) s row, x = true) :
    ∃ a, (compile (baseAssertions rawOps s row ++ indices.map defineTest ++ xs)).Sat a := by
  have hdr := map_rel (xs := indices) defineTest (fun _ => true) (defineTest_rel h)
  apply compile_sat (append_rel (append_rel (formula_rel B s row) hdr) hr)
  intro x hx
  simp only [List.mem_append,List.mem_map] at hx
  rcases hx with ((hx | ⟨_,_,rfl⟩) | hx)
  · exact ok _ hx
  · rfl
  · exact hb _ hx

#print axioms compile_with_tests

end DegreeFiveOClique.Census
