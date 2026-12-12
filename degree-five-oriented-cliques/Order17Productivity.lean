import Order17BaseAssertions

open Finset
open scoped BigOperators

namespace DegreeFiveOClique.Census

/-- Each entry is one selected incident arc and one satisfied semidegree
threshold. Both the strengthened and surplus generators use this order. -/
def productivityBits (B : Fin 17 → Fin 17 → Bool) (v : Fin 17) : List Bool :=
  let others := (List.finRange 17).filter (· != v)
  let bits (arc : Fin 17 → Bool) (d : Fin 17 → ℤ) :=
    others.flatMap (fun w => [2,3,4].map (fun k => arc w && decide (k ≤ d w)))
  bits (B v) (outD B) ++ bits (fun w => B w v) (inD B)

private theorem threshold3 (b : Bool) (d : ℤ) (h : 1 ≤ d ∧ d ≤ 4) :
    (([2,3,4].map (fun k => b && decide (k ≤ d))).countP id : ℤ) =
      (if b then d-1 else 0) := by
  obtain ⟨lo,hi⟩ := h
  cases b <;> interval_cases d <;> decide

private theorem count_flat {α} (f : α → List Bool) (xs : List α) :
    ((xs.flatMap f).countP id : ℤ) = (xs.map (fun i => ((f i).countP id : ℤ))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.countP_append,Nat.cast_add,List.map_cons,List.sum_cons,ih]

private theorem count_part (v : Fin 17) (arc : Fin 17 → Bool) (d : Fin 17 → ℤ)
    (hd : ∀ w, 1 ≤ d w ∧ d w ≤ 4) (hv : arc v = false) :
    ((((List.finRange 17).filter (· != v)).flatMap
      (fun w => [2,3,4].map (fun k => arc w && decide (k ≤ d w)))).countP id : ℤ) =
      ∑ w, (if arc w then 1 else 0) * (d w - 1) := by
  let f (w : Fin 17) := (if arc w then (1 : ℤ) else 0) * (d w - 1)
  rw [count_flat]
  have he (w : Fin 17) : (([2,3,4].map (fun k => arc w && decide (k ≤ d w))).countP id : ℤ) = f w := by
    rw [threshold3 _ _ (hd _)]
    cases h : arc w <;> simp [f,h]
  simp only [he]
  have hv' : f v = 0 := by simp [f,hv]
  have kept (xs : List (Fin 17)) : ((xs.filter (· != v)).map f).sum = (xs.map f).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x = v
      · subst x; simp [ih,hv']
      · simp [hx,ih]
  rw [kept,←List.ofFn_eq_map,Fin.sum_ofFn]

theorem productivity_count (B : Fin 17 → Fin 17 → Bool) (h : Oclique B)
    (hd : ∀ x, outD B x + inD B x ≤ 5) (v : Fin 17) (hv : outD B v + inD B v = 5) :
    ((productivityBits B v).countP id : ℤ) = 6 + ∑ w, routeSurplus B v w := by
  have bounds (w) : (1 ≤ outD B w ∧ outD B w ≤ 4) ∧ (1 ≤ inD B w ∧ inD B w ≤ 4) := by
    have := order17_positive_out B h (by simp) hd w
    have := order17_positive_in B h (by simp) hd w
    have := hd w
    omega
  unfold productivityBits
  rw [List.countP_append,Nat.cast_add,count_part v (B v) (outD B) (fun w => (bounds w).1) (h.1 v),
    count_part v (fun w => B w v) (inD B) (fun w => (bounds w).2) (h.1 v)]
  change (∑ w, a B v w * (outD B w - 1)) + (∑ w, a B w v * (inD B w - 1)) = _
  simp only [routeSurplus,sum_sub_distrib,sum_route,sum_req,Fintype.card_fin,Nat.cast_ofNat,
    mul_sub,mul_one,sum_add_distrib]
  change ((∑ w, a B v w * outD B w) - outD B v) + ((∑ w, a B w v * inD B w) - inD B v) = _
  omega

/-- The two bounds used by the strengthened-search productivity rules.
The sharper residual bound subtracts the actual anchor pair at this vertex. -/
theorem productivity_bounds {B s row sorted} (h : Oclique B) (hs : s = 1 ∨ s = 2)
    (p : PinnedRow B s row sorted) (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) {v : Fin 17} (hv : v ≠ 0) :
    let n : ℤ := (productivityBits B v).countP id
    let global := 6 - ((s : ℤ)-2)^2 - 2 * (rowFlags row + exteriorFlags B)
    (6 ≤ n ∧ n ≤ 6+global) ∧
      (6 + routeSurplus B v 0 ≤ n ∧ n ≤ 6 + routeSurplus B v 0 + repeatCap B s) := by
  obtain ⟨ho,hi⟩ := p.anchor_degrees hs
  have hz : outD B 0 + inD B 0 = 4 := by omega
  have hmax (x) : outD B x + inD B x ≤ 5 := by
    by_cases he : x = 0
    · subst x; omega
    · rw [hd _ he]
  have ht := order17_routeSurplus B (by simp) hz hd
  rw [order17_splitLossTotal B h (by simp) hz hd,ho,row_flags_exact p hd] at ht
  have nonnegative (S : Finset (Fin 17)) : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, routeSurplus B x y :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => routeSurplus_nonneg B h x y
  have hG := routeSurplus_erase_anchor B h v
  have hn := nonnegative (univ.erase v)
  have hrow := routeSurplus_other_row B h hv
  have hA : (∑ y,routeSurplus B 0 y) = (∑ i, continuationDegree B s i) - 12 := by
    rw [←continuationDegree_sum B (by omega) p.anchorOut p.anchorIn]
    simp [routeSurplus,sum_sub_distrib,sum_route,sum_req,hz]
    ring
  have hspl := sum_erase_add univ (routeSurplus B v) (mem_univ 0)
  have hnn : 0 ≤ ∑ y ∈ univ.erase 0, routeSurplus B v y := sum_nonneg fun y _ => routeSurplus_nonneg B h v y
  have hz' := routeSurplus_nonneg B h v 0
  simp only
  rw [productivity_count B h hmax v (hd _ hv)]
  unfold repeatCap
  rw [ho,row_flags_exact p hd]
  omega

#print axioms productivity_bounds

end DegreeFiveOClique.Census
