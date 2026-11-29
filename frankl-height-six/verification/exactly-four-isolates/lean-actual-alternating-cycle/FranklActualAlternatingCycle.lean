import FranklSaturatedFourTriples

/- Static draft, uncompiled. -/
namespace FranklForcingFiber
open FranklBlockIncidence
variable {α : Type*} [DecidableEq α]

private def MeetingPairs (C : Finset (Finset α)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty

private theorem meetingPairs_singleton (A : Finset α) :
    MeetingPairs ({A} : Finset (Finset α)) := by
  intro X hX Y hY hXY
  have hx : X = A := Finset.mem_singleton.mp hX
  have hy : Y = A := Finset.mem_singleton.mp hY
  exact False.elim (hXY (hx.trans hy.symm))

private theorem meetingPairs_insert {A : Finset α} {C : Finset (Finset α)}
    (hC : MeetingPairs C) (hA : ∀ B ∈ C, (A ∩ B).Nonempty) :
    MeetingPairs (insert A C) := by
  intro X hX Y hY hXY
  rcases Finset.mem_insert.mp hX with hx | hx
  · rcases Finset.mem_insert.mp hY with hy | hy
    · exact False.elim (hXY (hx.trans hy.symm))
    · subst X
      exact hA Y hy
  · rcases Finset.mem_insert.mp hY with hy | hy
    · subst Y
      rw [Finset.inter_comm X A]
      exact hA X hx
    · exact hC X hx Y hy hXY

/-- The six typed witnesses are used directly. Unlike generic proof search
over sixteen ordered pairs, the insertion lemma handles reversal once. -/
private theorem meetingPairs_four {P₁ P₂ Q₁ Q₂ : Finset α}
    (h₁₂ : (P₁ ∩ P₂).Nonempty) (h₁₃ : (P₁ ∩ Q₁).Nonempty)
    (h₁₄ : (P₁ ∩ Q₂).Nonempty) (h₂₃ : (P₂ ∩ Q₁).Nonempty)
    (h₂₄ : (P₂ ∩ Q₂).Nonempty) (h₃₄ : (Q₁ ∩ Q₂).Nonempty) :
    MeetingPairs ({P₁,P₂,Q₁,Q₂} : Finset (Finset α)) := by
  have hQ : MeetingPairs ({Q₁,Q₂} : Finset (Finset α)) :=
    meetingPairs_insert (meetingPairs_singleton Q₂) (by
      intro T hT
      have ht : T = Q₂ := Finset.mem_singleton.mp hT
      subst T
      exact h₃₄)
  have hP₂ : MeetingPairs ({P₂,Q₁,Q₂} : Finset (Finset α)) :=
    meetingPairs_insert hQ (by
      intro T hT
      rcases Finset.mem_insert.mp hT with ht | ht
      · subst T
        exact h₂₃
      · have ht' : T = Q₂ := Finset.mem_singleton.mp ht
        subst T
        exact h₂₄)
  exact meetingPairs_insert hP₂ (by
    intro T hT
    rcases Finset.mem_insert.mp hT with ht | ht
    · subst T
      exact h₁₂
    · rcases Finset.mem_insert.mp ht with ht' | ht'
      · subst T
        exact h₁₃
      · have ht'' : T = Q₂ := Finset.mem_singleton.mp ht'
        subst T
        exact h₁₄)

private theorem nonempty_inter_of_erase_mates {R S : Finset α} {u v : α}
    (h : ((R.erase u) ∩ (S.erase v)).Nonempty) : (R ∩ S).Nonempty := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨hxR,hxS⟩ := Finset.mem_inter.mp hx
  exact ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hxR,Finset.mem_of_mem_erase hxS⟩⟩

/-- The cyclic branch of two disjoint dual edges gives an isolated K4
component on four triple blocks. The premise is the concrete crossing
of the two pairs on each side; it is not inferred in this declaration
from failure of a four-drop certificate. -/
theorem actual_alternating_cycle_saturates_four_triples
    {G : Finset (Finset α)} {P₁ P₂ Q₁ Q₂ : Finset α} {p q : α}
    (hG : NoStrictMajority G) (hm : WeakMinimalGround G)
    (hDeg : ∀ v ∈ sources G, (sources G).card ≤ designDegree (starBlocks G) v + 3)
    (hP₁ : P₁ ∈ triples (starBlocks G)) (hP₂ : P₂ ∈ triples (starBlocks G))
    (hQ₁ : Q₁ ∈ triples (starBlocks G)) (hQ₂ : Q₂ ∈ triples (starBlocks G))
    (hpp : P₁ ≠ P₂) (hqq : Q₁ ≠ Q₂)
    (hp₁ : p ∈ P₁) (hp₂ : p ∈ P₂) (hq₁ : q ∈ Q₁) (hq₂ : q ∈ Q₂)
    (hDisjointDual : ∀ T ∈ triples (starBlocks G), p ∈ T → q ∉ T)
    (hCross : CrossingMatePairs (P₁.erase p) (P₂.erase p) (Q₁.erase q) (Q₂.erase q)) :
    let C : Finset (Finset α) := {P₁,P₂,Q₁,Q₂}
    C.card = 4 ∧
      (∀ A ∈ C, ∀ v ∈ A, ∃ D ∈ C, D ≠ A ∧ v ∈ D) ∧
      ∀ T ∈ triples (starBlocks G), T ∉ C → ∀ A ∈ C, Disjoint A T := by
  classical
  let C : Finset (Finset α) := {P₁,P₂,Q₁,Q₂}
  have hpq₁₁ : P₁ ≠ Q₁ := fun e => hDisjointDual P₁ hP₁ hp₁ (e.symm ▸ hq₁)
  have hpq₁₂ : P₁ ≠ Q₂ := fun e => hDisjointDual P₁ hP₁ hp₁ (e.symm ▸ hq₂)
  have hpq₂₁ : P₂ ≠ Q₁ := fun e => hDisjointDual P₂ hP₂ hp₂ (e.symm ▸ hq₁)
  have hpq₂₂ : P₂ ≠ Q₂ := fun e => hDisjointDual P₂ hP₂ hp₂ (e.symm ▸ hq₂)
  have hCc : C.card = 4 := by simp [C,hpp,hqq,hpq₁₁,hpq₁₂,hpq₂₁,hpq₂₂]
  have hCs : C ⊆ triples (starBlocks G) := by
    intro A hA
    change A ∈ ({P₁,P₂,Q₁,Q₂} : Finset (Finset α)) at hA
    simp only [Finset.mem_insert,Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact hP₁
    · exact hP₂
    · exact hQ₁
    · exact hQ₂
  have h₁₂ : (P₁ ∩ P₂).Nonempty := ⟨p,Finset.mem_inter.mpr ⟨hp₁,hp₂⟩⟩
  have h₃₄ : (Q₁ ∩ Q₂).Nonempty := ⟨q,Finset.mem_inter.mpr ⟨hq₁,hq₂⟩⟩
  obtain ⟨hm₁₃,hm₁₄,hm₂₃,hm₂₄⟩ := hCross
  have h₁₃ : (P₁ ∩ Q₁).Nonempty := nonempty_inter_of_erase_mates hm₁₃
  have h₁₄ : (P₁ ∩ Q₂).Nonempty := nonempty_inter_of_erase_mates hm₁₄
  have h₂₃ : (P₂ ∩ Q₁).Nonempty := nonempty_inter_of_erase_mates hm₂₃
  have h₂₄ : (P₂ ∩ Q₂).Nonempty := nonempty_inter_of_erase_mates hm₂₄
  have hMeet : MeetingPairs C := meetingPairs_four h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄
  have hD := starBlocks_pairDesign hG hm
  have hLocal := (deficit_le_two_local_classification hD hDeg).2
  have hD2 : ∀ v ∈ sources G, tripleDegree (starBlocks G) v ≤ 2 := by
    intro v hv
    have hh := hLocal v hv
    omega
  exact ⟨hCc,saturated_four_triples hD hCs hCc hD2 hMeet⟩

#print axioms actual_alternating_cycle_saturates_four_triples
end FranklForcingFiber
