import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Card

namespace FranklForcingFiber

variable {α : Type*} [DecidableEq α]

/-- Two distinct members of one exact trace slice yield a comparable pair
in that same slice. -/
theorem comparable_pair_of_equal_trace {G : Finset (Finset α)}
    {I T A B : Finset α}
    (hU : ∀ ⦃A B⦄, A ∈ G → B ∈ G → A ∪ B ∈ G)
    (hA : A ∈ G) (hB : B ∈ G) (hne : A ≠ B)
    (hAT : A ∩ I = T) (hBT : B ∩ I = T) :
    ∃ X ∈ G, ∃ Y ∈ G, X ∩ I = T ∧ Y ∩ I = T ∧ X ⊂ Y := by
  by_cases hsub : A ⊆ B
  · exact ⟨A, hA, B, hB, hAT, hBT,
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩⟩
  · have hjoin : (A ∪ B) ∩ I = T := by
      rw [Finset.union_inter_distrib_right, hAT, hBT, Finset.union_self]
    have hjne : B ≠ A ∪ B := by
      intro he
      apply hsub
      rw [he]
      exact Finset.subset_union_left
    exact ⟨B, hB, A ∪ B, hU hA hB, hBT, hjoin,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, hjne⟩⟩

/-- Joining the upper member of an avoiding pair to a member with a new
trace element is forbidden below a four-member source chain. -/
theorem avoiding_join_below_four_forbidden {G : Finset (Finset α)}
    {I A B Y P Q R S : Finset α} {o : α}
    (hU : ∀ ⦃A B⦄, A ∈ G → B ∈ G → A ∪ B ∈ G)
    (hH : ∀ ⦃A B C D E F H⦄, A ∈ G → B ∈ G → C ∈ G → D ∈ G →
      E ∈ G → F ∈ G → H ∈ G → A ⊂ B → B ⊂ C → C ⊂ D →
      D ⊂ E → E ⊂ F → F ⊂ H → False)
    (hA : A ∈ G) (hB : B ∈ G) (hY : Y ∈ G)
    (hP : P ∈ G) (hQ : Q ∈ G) (hR : R ∈ G) (hS : S ∈ G)
    (hAB : A ⊂ B) (hy : ¬ Y ∩ I ⊆ B ∩ I)
    (hbo : o ∉ B) (hyo : o ∉ Y) (hpo : o ∈ P)
    (hsub : B ∪ Y ⊆ P) (hPQ : P ⊂ Q) (hQR : Q ⊂ R) (hRS : R ⊂ S) :
    False := by
  have hBne : B ≠ B ∪ Y := by
    intro he
    apply hy
    intro x hx
    have ⟨hxY, hxI⟩ := Finset.mem_inter.mp hx
    have hxy : x ∈ B ∪ Y := Finset.mem_union.mpr (Or.inr hxY)
    exact Finset.mem_inter.mpr ⟨he.symm ▸ hxy, hxI⟩
  have hJne : B ∪ Y ≠ P := by
    intro he
    have hm : o ∈ B ∪ Y := he.symm ▸ hpo
    exact (Finset.mem_union.mp hm).elim hbo hyo
  exact hH hA hB (hU hB hY) hP hQ hR hS hAB
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, hBne⟩)
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hJne⟩) hPQ hQR hRS

#print axioms comparable_pair_of_equal_trace
#print axioms avoiding_join_below_four_forbidden

end FranklForcingFiber
