import FamilyRename
import EulerSeventeenDegrees

/-!
# Degree one at size 17: normalization

A linear saturated order-six design with 17 words and a label of frequency one
is relabelled so that

* the frequency-one label is `(0,0)` and its unique word is `0000`;
* the three partners `(1,0),(2,0),(3,0)` have nondecreasing frequencies
  (coordinate permutation fixing the leaf's group);
* in every group the free labels `1..5` are sorted by frequency, and labels of
  equal frequency by the incidence order of `sort_normalize`.
-/

set_option maxHeartbeats 400000

namespace LatinGap.PairEncoding.DegreeOne
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families Finset

/-- The normalized degree-one shape (before sorting free labels). -/
structure Shape (E : Design 6) : Prop where
  lin : Linear E
  sat : Saturated E
  card : E.card = 17
  zero : (fun _ => (0 : Fin 6)) ∈ E
  leaf : freq E (0, 0) = 1
  ord12 : freq E (1, 0) ≤ freq E (2, 0)
  ord23 : freq E (2, 0) ≤ freq E (3, 0)

theorem fourth_coord : ∀ g a b c x : Coord, g ≠ a → g ≠ b → g ≠ c → a ≠ b → a ≠ c → b ≠ c →
    x ≠ g → x ≠ a → x ≠ b → x = c := by decide

theorem perm_of_three {g a b c : Coord} (hga : g ≠ a) (hgb : g ≠ b) (hgc : g ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm Coord, σ 0 = g ∧ σ 1 = a ∧ σ 2 = b ∧ σ 3 = c := by
  obtain ⟨σ, h0, h1, h2⟩ := exists_coord_perm3 g a b hga hgb hab
  refine ⟨σ, h0, h1, h2, fourth_coord g a b c (σ 3) hga hgb hgc hab hac hbc ?_ ?_ ?_⟩
  · rw [← h0]; exact σ.injective.ne (by decide)
  · rw [← h1]; exact σ.injective.ne (by decide)
  · rw [← h2]; exact σ.injective.ne (by decide)

theorem other_three (g : Coord) :
    ∃ a b c : Coord, g ≠ a ∧ g ≠ b ∧ g ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  fin_cases g
  · exact ⟨1, 2, 3, by decide⟩
  · exact ⟨0, 2, 3, by decide⟩
  · exact ⟨0, 1, 3, by decide⟩
  · exact ⟨0, 1, 2, by decide⟩

/-- A coordinate permutation sending `0` to `g` and sorting the other three by `F`. -/
theorem exists_sorting_perm (g : Coord) (F : Coord → ℕ) :
    ∃ σ : Equiv.Perm Coord, σ 0 = g ∧ F (σ 1) ≤ F (σ 2) ∧ F (σ 2) ≤ F (σ 3) := by
  obtain ⟨a, b, c, hga, hgb, hgc, hab, hac, hbc⟩ := other_three g
  have pick : ∀ x y z : Coord, g ≠ x → g ≠ y → g ≠ z → x ≠ y → x ≠ z → y ≠ z →
      F x ≤ F y → F y ≤ F z →
      ∃ σ : Equiv.Perm Coord, σ 0 = g ∧ F (σ 1) ≤ F (σ 2) ∧ F (σ 2) ≤ F (σ 3) := by
    intro x y z h1 h2 h3 h4 h5 h6 l1 l2
    obtain ⟨σ, e0, e1, e2, e3⟩ := perm_of_three h1 h2 h3 h4 h5 h6
    exact ⟨σ, e0, by rw [e1, e2]; exact l1, by rw [e2, e3]; exact l2⟩
  rcases le_total (F a) (F b) with l1 | l1 <;> rcases le_total (F b) (F c) with l2 | l2 <;>
    rcases le_total (F a) (F c) with l3 | l3
  · exact pick a b c hga hgb hgc hab hac hbc l1 l2
  · exact pick a b c hga hgb hgc hab hac hbc l1 l2
  · exact pick a c b hga hgc hgb hac hab hbc.symm l3 l2
  · exact pick c a b hgc hga hgb hac.symm hbc.symm hab l3 l1
  · exact pick b a c hgb hga hgc hab.symm hbc hac l1 l3
  · exact pick b c a hgb hgc hga hbc hab.symm hac.symm l2 l3
  · exact pick c b a hgc hgb hga hbc.symm hac.symm hab.symm l2 l1
  · exact pick c b a hgc hgb hga hbc.symm hac.symm hab.symm l2 l1

/-- Every size-17 design with a frequency-one label has a normalized relabelling. -/
theorem shape_exists {D : Design 6} (lin : Linear D) (sat : Saturated D) (size : D.card = 17)
    {x : Label 6} (hx : freq D x = 1) : ∃ E : Design 6, Shape E := by
  obtain ⟨w, hw⟩ := Structure17.exists_unique_incident_of_freq_one hx
  have hmem : w ∈ incident D x := by rw [hw]; exact mem_singleton_self w
  have hwD : w ∈ D ∧ w x.1 = x.2 := mem_filter.mp hmem
  obtain ⟨σ, h0, h12, h23⟩ := exists_sorting_perm x.1 (fun c => freq D (c, w c))
  let lab : Coord → Fin 6 ≃ Fin 6 := fun c => Equiv.swap (w (σ c)) 0
  have hl (c : Coord) : lab c (w (σ c)) = 0 := Equiv.swap_apply_left _ _
  have hf (c : Coord) : freq (renameDesign σ lab D) (c, 0) = freq D (σ c, w (σ c)) := by
    have := rename_freq σ lab D c (w (σ c))
    rwa [hl] at this
  refine ⟨renameDesign σ lab D, renameDesign_linear lin _ _, renameDesign_saturated sat _ _,
    (renameDesign_card _ _ _).trans size, ?_, ?_, ?_, ?_⟩
  · have hm := rename_mem (idx := σ) (lab := lab) hwD.1
    have e : renameWords σ lab w = fun _ => (0 : Fin 6) := funext fun c => hl c
    rwa [e] at hm
  · rw [hf, h0, hwD.2]
    exact hx
  · rw [hf, hf]
    exact h12
  · rw [hf, hf]
    exact h23

/-- The normalized and sorted degree-one shape. -/
structure Sorted (G : Design 6) : Prop extends Shape G where
  pos : ∀ y : Label 6, 1 ≤ freq G y
  sorted : ∀ (g : Coord) (a b : Fin 6), 1 ≤ a.val → a < b → freq G (g, a) ≤ freq G (g, b)
  lexed : ∀ (g : Coord) (a b : Fin 6), 1 ≤ a.val → a < b → freq G (g, a) = freq G (g, b) →
    firstDifferenceOrder (geometricIncidence G g) a b

theorem sorted_of_shape {E : Design 6} (hE : Shape E) : ∃ G : Design 6, Sorted G := by
  obtain ⟨p, fix, lin', sat', card', hfreq, _, keep, sorted, lexed⟩ :=
    sort_normalize hE.lin hE.sat (fun _ => 1)
  have p0 (g : Coord) : p g 0 = 0 := fix g 0 Nat.zero_lt_one
  have f0 (g : Coord) :
      freq (renameDesign (Equiv.refl _) (fun g => (p g).symm) E) (g, 0) = freq E (g, 0) := by
    rw [hfreq, p0]
  have card'' := card'.trans hE.card
  refine ⟨_, ⟨⟨lin', sat', card'', keep _ hE.zero (fun _ => Nat.zero_lt_one), ?_, ?_, ?_⟩,
    fun y => Structure17.seventeen_freq_pos lin' sat' card'' y, sorted, lexed⟩⟩
  · rw [f0]; exact hE.leaf
  · rw [f0, f0]; exact hE.ord12
  · rw [f0, f0]; exact hE.ord23

theorem sorted_exists {D : Design 6} (lin : Linear D) (sat : Saturated D) (size : D.card = 17)
    {x : Label 6} (hx : freq D x = 1) : ∃ G : Design 6, Sorted G := by
  obtain ⟨E, hE⟩ := shape_exists lin sat size hx
  exact sorted_of_shape hE

/-- Frequency-one labels outside group 0 of a normalized design are partners of the leaf. -/
theorem leaf_partner {G : Design 6} (hG : Sorted G) {g : Coord} (hg : g ≠ 0) {a : Fin 6}
    (ha : freq G (g, a) = 1) : a = 0 := by
  obtain ⟨w, hw, hx, hy⟩ := Structure17.seventeen_leaves_same_word hG.lin hG.sat hG.card
    (x := (0, 0)) (y := (g, a)) (fun e => hg e.symm) hG.leaf ha
  have h0 : (fun _ => (0 : Fin 6)) ∈ incident G (0, 0) := mem_filter.mpr ⟨hG.zero, rfl⟩
  rw [hx, mem_singleton] at h0
  have h1 : w ∈ incident G (g, a) := by rw [hy]; exact mem_singleton_self w
  have := (mem_filter.mp h1).2
  rw [← h0] at this
  exact this.symm

/-- If a partner is a leaf, group 0 has no other frequency-one label. -/
theorem group0_unique {G : Design 6} (hG : Sorted G) {g : Coord} (hg : g ≠ 0)
    (hp : freq G (g, 0) = 1) {a : Fin 6} (ha : freq G (0, a) = 1) : a = 0 := by
  have := Structure17.seventeen_leaf_unique_in_group hG.lin hG.sat hG.card
    (x := (g, 0)) (y := (0, a)) (y' := (0, 0)) hg rfl hp ha hG.leaf
  exact congrArg Prod.snd this

#print axioms exists_sorting_perm
#print axioms shape_exists
#print axioms sorted_exists
#print axioms leaf_partner
#print axioms group0_unique

end LatinGap.PairEncoding.DegreeOne
