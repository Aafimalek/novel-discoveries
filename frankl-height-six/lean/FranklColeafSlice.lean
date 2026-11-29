import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Card

namespace FranklForcingFiber

variable {α : Type*} [DecidableEq α]

/-- In a union-closed slice of height at most three with all co-leaf
members, two distinct members cannot omit the same two leaves. -/
theorem coleaf_slice_pair_omissions_unique {B : Finset (Finset α)}
    {D X Y : Finset α} {u v : α}
    (closed : ∀ ⦃A C⦄, A ∈ B → C ∈ B → A ∪ C ∈ B)
    (noFour : ∀ ⦃A C E F⦄, A ∈ B → C ∈ B → E ∈ B → F ∈ B →
      A ⊂ C → C ⊂ E → E ⊂ F → False)
    (allBelow : ∀ ⦃A⦄, A ∈ B → A ⊆ D)
    (full : D ∈ B) (coleaf : ∀ x ∈ D, D.erase x ∈ B)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v)
    (hx : X ∈ B) (hy : Y ∈ B)
    (hux : u ∉ X) (huy : u ∉ Y) (hvx : v ∉ X) (hvy : v ∉ Y) : X = Y := by
  have hXY : X ∪ Y ∈ B := closed hx hy
  have hSub : X ∪ Y ⊆ D.erase u := by
    intro a ha
    apply Finset.mem_erase.mpr
    refine ⟨?_, allBelow hXY ha⟩
    intro he
    subst a
    exact (Finset.mem_union.mp ha).elim hux huy
  have hStrict : X ∪ Y ⊂ D.erase u := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hSub, ?_⟩
    intro he
    have hm : v ∈ D.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
    have hj : v ∈ X ∪ Y := he.symm ▸ hm
    exact (Finset.mem_union.mp hj).elim hvx hvy
  have hTop : D.erase u ⊂ D := Finset.erase_ssubset hu
  apply Finset.Subset.antisymm
  · by_contra h
    have hne : Y ≠ X ∪ Y := by
      intro e
      apply h
      rw [e]
      exact Finset.subset_union_left
    exact noFour hy hXY (coleaf u hu) full
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, hne⟩) hStrict hTop
  · by_contra h
    have hne : X ≠ X ∪ Y := by
      intro e
      apply h
      rw [e]
      exact Finset.subset_union_right
    exact noFour hx hXY (coleaf u hu) full
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, hne⟩) hStrict hTop

/-- Of any two distinct leaves, at least one is missing in at most
half the members of such a slice. -/
theorem coleaf_slice_one_leaf_missed_at_most_half {B : Finset (Finset α)}
    {D : Finset α} {u v : α}
    (closed : ∀ ⦃A C⦄, A ∈ B → C ∈ B → A ∪ C ∈ B)
    (noFour : ∀ ⦃A C E F⦄, A ∈ B → C ∈ B → E ∈ B → F ∈ B →
      A ⊂ C → C ⊂ E → E ⊂ F → False)
    (allBelow : ∀ ⦃A⦄, A ∈ B → A ⊆ D)
    (full : D ∈ B) (coleaf : ∀ x ∈ D, D.erase x ∈ B)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) :
    2 * (B.filter (fun X => u ∉ X)).card ≤ B.card ∨
      2 * (B.filter (fun X => v ∉ X)).card ≤ B.card := by
  let U := B.filter (fun X => u ∉ X)
  let V := B.filter (fun X => v ∉ X)
  change 2 * U.card ≤ B.card ∨ 2 * V.card ≤ B.card
  have hUnion : U ∪ V ⊆ B.erase D := by
    intro A hA
    apply Finset.mem_erase.mpr
    rcases Finset.mem_union.mp hA with hU | hV
    · have h := Finset.mem_filter.mp hU
      exact ⟨fun he => h.2 (he.symm ▸ hu), h.1⟩
    · have h := Finset.mem_filter.mp hV
      exact ⟨fun he => h.2 (he.symm ▸ hv), h.1⟩
  have hInter : (U ∩ V).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro A hA C hC
    have ⟨haU, haV⟩ := Finset.mem_inter.mp hA
    have ⟨hcU, hcV⟩ := Finset.mem_inter.mp hC
    have ⟨ha, hau⟩ := Finset.mem_filter.mp haU
    have ⟨hc, hcu⟩ := Finset.mem_filter.mp hcU
    exact coleaf_slice_pair_omissions_unique closed noFour allBelow full coleaf hu hv huv
      ha hc hau hcu (Finset.mem_filter.mp haV).2 (Finset.mem_filter.mp hcV).2
  have hUnionCard := Finset.card_le_card hUnion
  have hErase := Finset.card_erase_add_one full
  have hSum := Finset.card_union_add_card_inter U V
  omega

#print axioms coleaf_slice_pair_omissions_unique
#print axioms coleaf_slice_one_leaf_missed_at_most_half

end FranklForcingFiber
