import Order17WeightBounds

open Finset

namespace DegreeFiveOClique.Census

/-- In branch (1,16,1) the only discrepancy outside {-1,1} away
from the anchor is +3 at vertex one. -/
def bonus (B : Fin 17 → Fin 17 → Bool) (v : Fin 17) : ℤ :=
  if v = 1 then 2 else if outD B v = 3 then 1 else 0

theorem special_row {row : CaseRow} (hr : (table 1)[16]? = some row) :
    rowFlags row = 1 ∧ row.degrees 0 = 4 ∧ (∑ i, row.degrees i) = 12 ∧
    weightTarget 1 row = 12 := by
  have h : (table 1)[16]? = some table1[16] := by rfl
  rw [h] at hr
  cases hr
  decide +kernel

private theorem bonus_value {B row} (h : Oclique B) (p : PinnedRow B 1 row false)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5)
    (hr : (table 1)[16]? = some row) (hf : (1 : ℤ) = rowFlags row + exteriorFlags B)
    {v} (hv : v ≠ 0) : discrepancy B v = 2 * bonus B v - 1 := by
  have hi := (special_row hr).2.1
  have ho : outD B 1 = 4 := by
    have ht := (p.directions 0).trans hi
    simpa [continuationDegree,anchorNeighbor] using ht
  have ht := hd v hv
  have hl := order17_positive_out B h (by simp) (p.maxDegree (Or.inl rfl) hd) v
  have hu := order17_positive_in B h (by simp) (p.maxDegree (Or.inl rfl) hd) v
  unfold discrepancy bonus
  by_cases h1 : v = 1
  · subst v; rw [if_pos rfl]; omega
  let S := (univ.erase 0).filter fun x => outD B x = 1 ∨ outD B x = 4
  have hc : S.card = 1 := by
    have := row_flags_exact p hd
    change (S.card : ℤ) = _ at this
    omega
  have hm : (1 : Fin 17) ∈ S := by simp [S,ho]
  have he : v ∉ S := fun hv' => h1 ((Finset.card_le_one.mp (le_of_eq hc)) v hv' 1 hm)
  simp only [S,mem_filter,mem_erase,hv,ne_eq,not_false_eq_true,mem_univ,true_and] at he
  rw [if_neg h1]
  split <;> omega

private theorem weight_erase (f : Fin 17 → Fin 17 → ℤ) (hz : ∀ y, f 0 y = 0) :
    pairSum univ f = pairSum (univ.erase 0) f := by
  unfold pairSum
  rw [←sum_erase_add _ _ (mem_univ (0 : Fin 17))]
  simp only [hz,ite_self,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro x _
  rw [←sum_erase_add _ _ (mem_univ (0 : Fin 17))]
  simp [show ¬ x < 0 by omega]

theorem special_weight {B row} (h : Oclique B) (p : PinnedRow B 1 row false)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5)
    (hr : (table 1)[16]? = some row) (hf : (1 : ℤ) = rowFlags row + exteriorFlags B) :
    pairSum (univ.erase 0) (fun u v => (bonus B u + bonus B v) * routeSurplus B u v) = 6 ∧
    pairSum (univ.erase 0) (routeSurplus B) = 3 := by
  obtain ⟨_,_,hd12,hw12⟩ := special_row hr
  have hs : 1 = 1 ∨ 1 = 2 := Or.inl rfl
  obtain ⟨ho,hi⟩ := p.anchor_degrees hs
  have hz : outD B 0 + inD B 0 = 4 := by omega
  have total : pairSum (univ.erase 0) (routeSurplus B) = 3 := by
    rw [(row_budget h hs p hd).2,←hf,hd12]
    norm_num
  have hrow : (∑ y, routeSurplus B 0 y) = 0 := by
    have eq := continuationDegree_sum B (by decide : 1 ≤ 4) p.anchorOut p.anchorIn
    simp only [p.directions,hd12] at eq
    simp [routeSurplus,sum_sub_distrib,sum_route,sum_req,hz,eq]
  have zero (y) : routeSurplus B 0 y = 0 := by
    have hm := single_le_sum (fun v _ => routeSurplus_nonneg B h 0 v) (mem_univ y)
    have := routeSurplus_nonneg B h 0 y
    omega
  have hw := order17_repeatWeight B h hz hd
  rw [p.anchor_delta hs,adjacent_sum hs p hd] at hw
  unfold weightTarget at hw12
  rw [hw12,weight_erase _ (by intro y; simp [zero])] at hw
  let S : Finset (Fin 17) := univ.erase 0
  have eq :
      pairSum S (fun u v => (discrepancy B u + discrepancy B v) * routeSurplus B u v) =
        2 * pairSum S (fun u v => (bonus B u + bonus B v) * routeSurplus B u v) -
        2 * pairSum S (routeSurplus B) := by
    simp only [pairSum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    rw [bonus_value h p hd hr hf (ne_of_mem_erase hu),bonus_value h p hd hr hf (ne_of_mem_erase hv)]
    split <;> ring
  rw [eq,total] at hw
  exact ⟨by unfold S at hw; omega,total⟩

#print axioms special_weight

end DegreeFiveOClique.Census
