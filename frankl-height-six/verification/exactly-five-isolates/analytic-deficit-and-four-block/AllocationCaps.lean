import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

namespace FranklAllocationCaps

def allocationCap : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 5
  | 5 => 10
  | _ => 0

theorem allocation_table :
    ∀ a b c : Fin 9, 0 < a.val → a.val ≤ b.val → b.val ≤ c.val →
      a.val + b.val + c.val ≤ 8 →
      3 * a.val * b.val ≤
        a.val + b.val + c.val + allocationCap (a.val + b.val + c.val - 3) := by
  decide

def budgetBound : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 6
  | 5 => 10
  | _ => 0

theorem cap_step : ∀ a b : Fin 6, a.val + b.val ≤ 5 →
    allocationCap a.val + budgetBound b.val ≤ budgetBound (a.val + b.val) := by
  decide

theorem total_excess_cap (es : List Nat) (h : es.sum ≤ 5) :
    (es.map allocationCap).sum ≤ budgetBound es.sum := by
  induction es with
  | nil => decide
  | cons e es ih =>
    simp only [List.sum_cons] at h
    simp only [List.map_cons, List.sum_cons]
    have he : e < 6 := by omega
    have hes : es.sum < 6 := by omega
    have hm := cap_step ⟨e, he⟩ ⟨es.sum, hes⟩ h
    have htail := ih (by omega)
    exact Nat.le_trans (Nat.add_le_add_left htail _) hm

/-- A triple needs at least three groups, i.e. k >= d+4. The merged
anchor reduces the remaining numeric case to d=3, k=7, t=4. -/
theorem merged_anchor_reduction (d k t Sp : Nat)
    (hdlo : 3 ≤ d) (hdhi : d ≤ 5) (hk : d + 4 ≤ k)
    (h3 : d = 3 → Sp ≤ 9 ∧ 3*t ≤ k+5 ∧ k+10 ≤ Sp+2*t)
    (h4 : d = 4 → Sp ≤ 14 ∧ 3*t ≤ k+5 ∧ 2*k+10 ≤ Sp+2*t)
    (h5 : d = 5 → Sp ≤ 20 ∧ 3*t ≤ k+9 ∧ 3*k+9 ≤ Sp+2*t) :
    d = 3 ∧ k = 7 ∧ t = 4 ∧ Sp = 9 := by
  by_cases he3 : d = 3
  · obtain ⟨a,b,c⟩ := h3 he3
    omega
  · by_cases he4 : d = 4
    · obtain ⟨a,b,c⟩ := h4 he4
      omega
    · have he5 : d = 5 := by omega
      obtain ⟨a,b,c⟩ := h5 he5
      omega

/-- Arithmetic after the mixed omissions are constructed for a
four-block and exterior disjoint triples. -/
theorem fourBlock_triple_no_slack (Q k t n : ℕ)
    (hLower : Q + k + 5 + 5*(3*t+2) ≤ n + 2*t)
    (hUpper : n ≤ Q + k + 1) : False := by
  omega

/-- Arithmetic after the mixed omissions are constructed in the
sole four-block case. -/
theorem sole_fourBlock_no_slack (Q k n : ℕ) (hk : 5 ≤ k)
    (hLower : Q + k + 4 + 5*(k-2) ≤ n)
    (hUpper : n ≤ Q + 2*k + 2) : False := by
  omega

#print axioms fourBlock_triple_no_slack
#print axioms sole_fourBlock_no_slack
#print axioms allocation_table
#print axioms total_excess_cap
#print axioms merged_anchor_reduction
end FranklAllocationCaps
