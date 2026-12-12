import Order17CensusSearch

open Finset
open scoped BigOperators

namespace DegreeFiveOClique.Census

private theorem sum16 (f : Fin 16 → ℤ) : ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15))))))))))))))) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

private theorem limits_of_feasible {s E M D} (hs : s = 1 ∨ s = 2) (h : FeasibleCensus s E M D) :
    ∀ p ∈ points s E M, p.2 ≤ p.1.limit := by
  have schema : ∀ p ∈ axes s, p.1.limit = (match p.2 with
      | .arc _ _ => 1 | .mask _ => 12) := by
    rcases hs with rfl | rfl <;> decide
  intro p hp
  obtain ⟨⟨q,x⟩, hx, rfl⟩ := List.mem_map.mp hp
  have hl := schema _ hx
  cases x with
  | arc i j =>
    have hn := h.nonnegArc j i
    have ho := h.oriented i j
    change (E i j).toNat ≤ q.limit
    change q.limit = 1 at hl
    omega
  | mask m =>
    have hc := single_le_sum (s := (univ : Finset (Fin 16))) (fun i _ => h.nonnegMask i) (mem_univ m)
    rw [h.columns] at hc
    change (M m).toNat ≤ q.limit
    change q.limit = 12 at hl
    omega

set_option maxHeartbeats 4000000 in
/-- These are the four singleton counts and the exact residual column
count in the resource search. Each non-singleton coordinate is charged
to precisely the rows contributing to its continuation degree. -/
private theorem charges_of_feasible {s E M D} (hs : s = 1 ∨ s = 2) (h : FeasibleCensus s E M D) :
    (∀ r, used (points s E M) r ≤ capacity D r) ∧
    (∀ i : Fin 4, capacity D i.val - used (points s E M) i.val = singles M i) ∧
    capacity D 15 - used (points s E M) 15 =
      singles M 0 + singles M 1 + singles M 2 + singles M 3 := by
  have singleBits : singles M = ![(M 1).toNat, (M 2).toNat, (M 4).toNat, (M 8).toNat] := by
    funext i
    fin_cases i <;> rfl
  rw [singleBits]
  have hd0 := h.degrees 0
  have hd1 := h.degrees 1
  have hd2 := h.degrees 2
  have hd3 := h.degrees 3
  have hb0 := (h.bounds 0).2
  have hb1 := (h.bounds 1).2
  have hb2 := (h.bounds 2).2
  have hb3 := (h.bounds 3).2
  have hc := h.columns
  have hm0 := h.nonempty
  have hm1 := h.nonnegMask 1
  have hm2 := h.nonnegMask 2
  have hm4 := h.nonnegMask 4
  have hm8 := h.nonnegMask 8
  have hl0 := h.loopless 0
  have hl1 := h.loopless 1
  have hl2 := h.loopless 2
  have hl3 := h.loopless 3
  have h01 := h.oriented 0 1
  have h02 := h.oriented 0 2
  have h03 := h.oriented 0 3
  have h12 := h.oriented 1 2
  have h13 := h.oriented 1 3
  have h23 := h.oriented 2 3
  rcases hs with rfl | rfl <;>
    norm_num [fixedDegree, oppositeDegree, columnDegree, sum16, Fin.sum_univ_four, Fin.isValue]
      at hd0 hd1 hd2 hd3 hb0 hb1 hb2 hb3 hc <;>
    simp +decide at hd0 hd1 hd2 hd3 hb0 hb1 hb2 hb3 <;>
    refine ⟨?_, ?_, ?_⟩
  all_goals first | intro r; fin_cases r | skip
  all_goals
    norm_num [used, points, axes, axes1, axes2, coordinateValue, weight, capacity, Matrix.cons_val,
      List.count_cons, Int.toNat_of_nonneg (h.nonnegArc _ _), Int.toNat_of_nonneg (h.nonnegMask _), Fin.isValue]
    simp +decide
    try simp only [show (3 : Fin 16).val = 3 by rfl, show (3 : Fin 4).val = 3 by rfl,
      show (⟨3, by decide⟩ : Fin 4) = 3 by rfl,
      show (((2 : Nat)^3 : Nat) : Fin 16) = 8 by decide]
    omega

theorem feasible_mem_search {s E M D} (hs : s = 1 ∨ s = 2) (h : FeasibleCensus s E M D) :
    censusCode s E M ∈ censusSearch s D := by
  obtain ⟨hr,hd,hc⟩ := charges_of_feasible hs h
  have hm := mem_allocations (points s E M) (capacity D) (limits_of_feasible hs h) hr
    (singles M) hd hc
  have singles_eq : List.ofFn (singles M) = [singles M 0, singles M 1, singles M 2, singles M 3] := by
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  simpa [censusCode, censusSearch, points, List.map_map, Function.comp_def, singles_eq] using hm

#print axioms feasible_mem_search

end DegreeFiveOClique.Census
