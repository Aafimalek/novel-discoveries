import Order17TableCover

open Finset
open scoped BigOperators

namespace DegreeFiveOClique.Census

private theorem budget_of_feasible {s E M D} (h : FeasibleCensus s E M D) :
    arithmeticBudget s (List.ofFn D) = true := by
  let P (i : Fin 4) := D i = 1 ∨ D i = 4
  let xs := (List.finRange 4).filter fun i => decide (P i)
  have he : xs.toFinset = univ.filter P := by ext i; simp [xs, List.mem_finRange]
  have hc : (List.ofFn D).countP (fun d => decide (d = 1 ∨ d = 4)) = (univ.filter P).card := by
    rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter, ← he]
    exact (List.toFinset_card_of_nodup ((List.nodup_finRange 4).filter _)).symm
  simp only [arithmeticBudget, decide_eq_true_eq, Fin.sum_ofFn, hc]
  exact ⟨h.lower,h.budget⟩

/-- A table address includes the specific side-preserving change of labels
and the complete internal-arc and exterior-mask coordinates. -/
structure RealizesTable (s : Nat) (E : Fin 4 → Fin 4 → ℤ) (M : Fin 16 → ℤ)
    (D : Fin 4 → ℤ) (idx : Nat) (p : Relabel) (row : CaseRow) : Prop where
  address : (table s)[idx]? = some row
  relabel : permittedRelabel s p = true
  degrees : rowDegrees row p = List.ofFn D
  coordinates : rowCode s row p = censusCode s E M

theorem address_of_checks {s E M D}
    (h : FeasibleCensus s E M D)
    (occurs : censusCode s E M ∈ censusSearch s D)
    (checks : ∀ a b c d, checkedCoverage s (degreeVector a b c d) = true) :
    ∃ idx p row, RealizesTable s E M D idx p row := by
  have hd (i : Fin 4) : 1 ≤ D i ∧ D i ≤ 4 := by
    have hn : 0 ≤ oppositeDegree E s i := sum_nonneg fun j _ => by
      split <;> exact h.nonnegArc _ _
    have hb := h.bounds i
    omega
  let offset (i : Fin 4) : Fin 4 := ⟨(D i - 1).toNat, by have := hd i; omega⟩
  have hoff (i : Fin 4) : ((offset i).val : ℤ) + 1 = D i := by
    change ((D i - 1).toNat : ℤ) + 1 = D i
    have := hd i
    omega
  have heq : degreeVector (offset 0) (offset 1) (offset 2) (offset 3) = D := by
    funext i
    fin_cases i <;> exact hoff _
  have ht := checks (offset 0) (offset 1) (offset 2) (offset 3)
  rw [heq] at ht
  simp only [checkedCoverage, budget_of_feasible h, if_true] at ht
  have hx := List.all_eq_true.mp ht _ occurs
  obtain ⟨idx,_,row,p,hi,_,hp,hds,hcode⟩ := allowed_address (List.contains_iff_mem.mp hx)
  exact ⟨idx,p,row,hi,hp,hds,hcode⟩

end DegreeFiveOClique.Census
