import Order17Profile

open Finset
open scoped BigOperators

namespace DegreeFiveOClique

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (A : V → V → Bool)

/-- The number of routes in excess of the clique requirement for an ordered pair. -/
def routeSurplus (x y : V) : ℤ := r A x y - req x y

/-- Half the total loss shown here is the route loss at a degree-five vertex
relative to the balanced semidegrees 2 and 3. -/
def splitLoss (x : V) : ℤ := (outD A x - 2) * (outD A x - 3)

lemma routeSurplus_nonneg (h : Oclique A) (x y : V) : 0 ≤ routeSurplus A x y :=
  sub_nonneg.mpr (route_lower A h x y)

lemma routeSurplus_symm (x y : V) : routeSurplus A x y = routeSurplus A y x := by
  simp [routeSurplus, r, req, eq_comm, add_comm]

lemma routeSurplus_self (h : Oclique A) (x : V) : routeSurplus A x x = 0 := by
  have prod_zero (z : V) : a A x z * a A z x = 0 := by
    cases e : A x z with
    | false => simp [a, e]
    | true => simp [a, e, h.2.1 x z e]
  have hl : a A x x = 0 := by simp [a, h.1]
  simp [routeSurplus, r, req, hl, prod_zero]

private lemma symmetric_sum_erase (f : V → V → ℤ) (hs : ∀ x y, f x y = f y x)
    {s : Finset V} {z : V} (hz : z ∈ s) (hzz : f z z = 0) :
    (∑ x ∈ s, ∑ y ∈ s, f x y) =
      (∑ x ∈ s.erase z, ∑ y ∈ s.erase z, f x y) + 2 * ∑ y ∈ s.erase z, f z y := by
  have hr (x : V) : (∑ y ∈ s, f x y) = (∑ y ∈ s.erase z, f x y) + f x z :=
    (sum_erase_add s (f x) hz).symm
  have hc : (∑ y ∈ s.erase z, f y z) = ∑ y ∈ s.erase z, f z y :=
    sum_congr rfl fun y _ => hs y z
  calc
    _ = (∑ x ∈ s.erase z, ∑ y ∈ s, f x y) + ∑ y ∈ s, f z y :=
      (sum_erase_add s _ hz).symm
    _ = _ := by simp only [hr, sum_add_distrib, hc, hzz, add_zero]; ring

/-- Exact total excess on pairs away from the anchor, counted twice. -/
theorem routeSurplus_erase_anchor (h : Oclique A) (z : V) :
    (∑ x ∈ univ.erase z, ∑ y ∈ univ.erase z, routeSurplus A x y) =
      (∑ x, ∑ y, routeSurplus A x y) - 2 * ∑ y, routeSurplus A z y := by
  have he := symmetric_sum_erase (routeSurplus A) (routeSurplus_symm A)
    (mem_univ z) (routeSurplus_self A h z)
  have hr : (∑ y, routeSurplus A z y) = ∑ y ∈ univ.erase z, routeSurplus A z y := by
    have he := sum_erase_add univ (routeSurplus A z) (mem_univ z)
    rw [routeSurplus_self A h, add_zero] at he
    exact he.symm
  rw [hr]
  omega

/-- The part of any other vertex's row away from the anchor consumes
at most half the ordered-pair excess remaining after removing the anchor. -/
theorem routeSurplus_other_row (h : Oclique A) {z u : V} (huz : u ≠ z) :
    2 * (∑ v ∈ univ.erase z, routeSurplus A u v) ≤
      (∑ x, ∑ y, routeSurplus A x y) - 2 * ∑ y, routeSurplus A z y := by
  rw [← routeSurplus_erase_anchor A h z]
  have hu : u ∈ univ.erase z := mem_erase.mpr ⟨huz, mem_univ u⟩
  have he := symmetric_sum_erase (routeSurplus A) (routeSurplus_symm A)
    hu (routeSurplus_self A h u)
  have hn : 0 ≤ ∑ x ∈ (univ.erase z).erase u, ∑ y ∈ (univ.erase z).erase u,
      routeSurplus A x y := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        routeSurplus_nonneg A h _ _
  have hr : (∑ v ∈ univ.erase z, routeSurplus A u v) =
      ∑ v ∈ (univ.erase z).erase u, routeSurplus A u v := by
    symm
    simpa [routeSurplus_self A h] using
      (sum_erase_add (univ.erase z) (routeSurplus A u) hu)
  rw [hr, he]
  omega

lemma splitLoss_nonneg (x : V) : 0 ≤ splitLoss A x := by
  unfold splitLoss
  by_cases hx : outD A x ≤ 2
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- The exact route count for the unique degree-four vertex and sixteen
degree-five vertices, with sources and sinks still allowed. -/
theorem order17_routeSurplus (hn : Fintype.card V = 17) {z : V}
    (hz : outD A z + inD A z = 4)
    (hdeg : ∀ x, x ≠ z → outD A x + inD A x = 5) :
    (∑ x, ∑ y, routeSurplus A x y) =
      12 - 2 * (outD A z - 2)^2 - 2 * ∑ x ∈ univ.erase z, splitLoss A x := by
  classical
  unfold routeSurplus
  simp only [sum_sub_distrib]
  rw [total_route, total_req, hn]
  let wt (x : V) := outD A x + inD A x + 2 * (inD A x * outD A x)
  change (∑ x, wt x) - (17 : ℤ) * (17 - 1) = _
  have hweight (x : V) (hx : x ∈ univ.erase z) : wt x = 17 - 2 * splitLoss A x := by
    have hi : inD A x = 5 - outD A x := by
      have := hdeg x (ne_of_mem_erase hx)
      omega
    simp only [wt, splitLoss, hi]
    ring
  have hanchor : wt z = 12 - 2 * (outD A z - 2)^2 := by
    have hi : inD A z = 4 - outD A z := by omega
    simp only [wt, hi]
    ring
  have hcard : (univ.erase z).card = 16 := by simp [card_erase_of_mem, hn]
  rw [← sum_erase_add _ _ (mem_univ z), hanchor, sum_congr rfl hweight]
  simp [sum_sub_distrib, ← mul_sum, hcard]
  ring

/-- The excess in the anchor's row is counted twice in the total. -/
theorem order17_anchorBudget (h : Oclique A) (hn : Fintype.card V = 17) {z : V}
    (hz : outD A z + inD A z = 4)
    (hdeg : ∀ x, x ≠ z → outD A x + inD A x = 5) :
    (∑ y, routeSurplus A z y) ≤
      6 - (outD A z - 2)^2 - ∑ x ∈ univ.erase z, splitLoss A x := by
  classical
  let row := ∑ y, routeSurplus A z y
  have hpart : row + (∑ x ∈ univ.erase z, ∑ y, routeSurplus A x y) =
      ∑ x, ∑ y, routeSurplus A x y := by
    rw [← sum_erase_add _ _ (mem_univ z)]
    exact add_comm _ _
  have hcol : (∑ x ∈ univ.erase z, routeSurplus A x z) = row := by
    unfold row
    rw [← sum_erase_add _ _ (mem_univ z), routeSurplus_self A h, add_zero]
    exact sum_congr rfl fun _ _ => routeSurplus_symm A _ _
  have hle (x : V) : routeSurplus A x z ≤ ∑ y, routeSurplus A x y :=
    single_le_sum (fun y _ => routeSurplus_nonneg A h x y) (mem_univ z)
  have hbound := sum_le_sum (s := univ.erase z) (fun x _ => hle x)
  rw [hcol] at hbound
  have ht := order17_routeSurplus A hn hz hdeg
  omega

lemma oclique_relabel {X : Type*} (E : X ≃ V) (h : Oclique A) :
    Oclique (fun x y => A (E x) (E y)) := by
  refine ⟨fun x => h.1 (E x), fun x y => h.2.1 (E x) (E y), ?_⟩
  intro x y hxy
  rcases h.2.2 (E x) (E y) (fun e => hxy (E.injective e)) with
    hxy | hyx | ⟨z,hxz,hzy⟩ | ⟨z,hyz,hzx⟩
  · exact Or.inl hxy
  · exact Or.inr (Or.inl hyx)
  · exact Or.inr (Or.inr (Or.inl ⟨E.symm z, by simpa, by simpa⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨E.symm z, by simpa, by simpa⟩))

lemma degrees_relabel {X : Type*} [Fintype X] (E : X ≃ V) (x : X) :
    outD (fun i j => A (E i) (E j)) x = outD A (E x) ∧
    inD (fun i j => A (E i) (E j)) x = inD A (E x) := by
  constructor <;> first
    | exact Fintype.sum_equiv E _ _ (fun _ => rfl)

/-- Any order-17 example can be labelled by `Fin 17` with its unique
degree-four vertex at label zero. -/
theorem order17_relabel (h : Oclique A) (hn : Fintype.card V = 17)
    (hd : ∀ x, outD A x + inD A x ≤ 5) :
    ∃ B : Fin 17 → Fin 17 → Bool, Oclique B ∧ outD B 0 + inD B 0 = 4 ∧
      ∀ x, x ≠ 0 → outD B x + inD B x = 5 := by
  classical
  obtain ⟨z, hz, hothers⟩ := order17_degreeProfile A h hn hd
  let F := (Fintype.equivFinOfCardEq hn).symm
  let E := (Equiv.swap (0 : Fin 17) (F.symm z)).trans F
  have hE : E 0 = z := by simp [E, F]
  refine ⟨fun x y => A (E x) (E y), oclique_relabel A E h, ?_, ?_⟩
  · rw [(degrees_relabel A E 0).1, (degrees_relabel A E 0).2, hE]
    exact hz
  · intro x hx
    rw [(degrees_relabel A E x).1, (degrees_relabel A E x).2]
    exact hothers (E x) (fun e => hx (E.injective (e.trans hE.symm)))

#print axioms order17_routeSurplus
#print axioms routeSurplus_other_row
#print axioms order17_anchorBudget
#print axioms order17_relabel

end DegreeFiveOClique
