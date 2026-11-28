import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic

namespace FranklJoinDeletion
variable {α : Type*} [DecidableEq α]

def Closed (B : Finset (Finset α)) : Prop :=
  ∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B

def Irred (B : Finset (Finset α)) (A : Finset α) : Prop :=
  ¬ ∃ X ∈ B, ∃ Y ∈ B, X ⊂ A ∧ Y ⊂ A ∧ X ∪ Y = A

theorem erase_preserves_closed {B : Finset (Finset α)} {A : Finset α}
    (hB : Closed B) (hA : Irred B A) : Closed (B.erase A) := by
  intro X hX Y hY
  obtain ⟨hnX, hmX⟩ := Finset.mem_erase.mp hX
  obtain ⟨hnY, hmY⟩ := Finset.mem_erase.mp hY
  refine Finset.mem_erase.mpr ⟨?_, hB X hmX Y hmY⟩
  intro h
  have hx : X ⊆ A := h ▸ Finset.subset_union_left
  have hy : Y ⊆ A := h ▸ Finset.subset_union_right
  exact hA ⟨X, hmX, Y, hmY, Finset.ssubset_iff_subset_ne.mpr ⟨hx, hnX⟩,
    Finset.ssubset_iff_subset_ne.mpr ⟨hy, hnY⟩, h⟩

theorem exists_irred_subset_with_point {B : Finset (Finset α)} {A : Finset α}
    {x : α} (hA : A ∈ B) (hx : x ∈ A) :
    ∃ C ∈ B, C ⊆ A ∧ x ∈ C ∧ Irred B C := by
  classical
  suffices aux : ∀ n : ℕ, ∀ T : Finset α, T.card = n → T ∈ B → x ∈ T →
      ∃ C ∈ B, C ⊆ T ∧ x ∈ C ∧ Irred B C by
    exact aux A.card A rfl hA hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hcard hT hxt
    by_cases hir : Irred B T
    · exact ⟨T, hT, Finset.Subset.rfl, hxt, hir⟩
    · have hex : ∃ X ∈ B, ∃ Y ∈ B, X ⊂ T ∧ Y ⊂ T ∧ X ∪ Y = T :=
        Classical.not_not.mp hir
      obtain ⟨X, hX, Y, hY, hXT, hYT, hXY⟩ := hex
      have hm : x ∈ X ∪ Y := hXY.symm ▸ hxt
      rcases Finset.mem_union.mp hm with hxX | hxY
      · obtain ⟨C, hC, hsub, hxc, hi⟩ :=
          ih X.card (hcard ▸ Finset.card_lt_card hXT) X rfl hX hxX
        exact ⟨C, hC, hsub.trans (le_of_lt hXT), hxc, hi⟩
      · obtain ⟨C, hC, hsub, hxc, hi⟩ :=
          ih Y.card (hcard ▸ Finset.card_lt_card hYT) Y rfl hY hxY
        exact ⟨C, hC, hsub.trans (le_of_lt hYT), hxc, hi⟩

#print axioms erase_preserves_closed
#print axioms exists_irred_subset_with_point
end FranklJoinDeletion
