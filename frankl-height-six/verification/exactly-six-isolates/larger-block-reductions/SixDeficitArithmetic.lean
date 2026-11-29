import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

namespace FranklSixDeficit

/-- Nonnegative caps for the excess from one triple-label class. -/
def allocationCap : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 5
  | 5 => 10
  | 6 => 18
  | 7 => 17
  | 8 => 25
  | _ => 0

theorem allocation_table : ∀ a b c : Fin 12,
    0 < a.val → a.val ≤ b.val → b.val ≤ c.val →
    a.val+b.val+c.val ≤ 11 →
    3*a.val*b.val ≤ a.val+b.val+c.val+
       allocationCap (a.val+b.val+c.val-3) := by
  decide

def budgetCap : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 6
  | 5 => 10
  | 6 => 18
  | 7 => 18
  | 8 => 25
  | _ => 0

theorem cap_step : ∀ a b : Fin 9, a.val+b.val≤8 →
    allocationCap a.val + budgetCap b.val ≤ budgetCap (a.val+b.val) := by
  decide

theorem total_cap (xs : List Nat) (h : xs.sum≤8) :
    (xs.map allocationCap).sum ≤ budgetCap xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.sum_cons] at h
    simp only [List.map_cons,List.sum_cons]
    have hx : x < 9 := by omega
    have ht : xs.sum < 9 := by omega
    exact Nat.le_trans (Nat.add_le_add_left (ih (by omega)) _)
      (cap_step ⟨x,hx⟩ ⟨xs.sum,ht⟩ h)

/-- In the d=6 boundary, a split group loss cannot reach the requirement. -/
theorem split_boundary (k t s : Nat)
    (hk : 10 ≤ k) (hK : k ≤ 11) (ht : 3*t ≤ k+17)
    (hs : s ≤ 22) (hneed : 3*k+11 ≤ s+2*t) : False := by omega

theorem fc_profiles_force (a b c one : Nat)
    (ha : a ≤ 20) (hb : b ≤ 15) (hc : c ≤ 6) (ho : one ≤ 1)
    (h : 14 ≤ a+b+c+one) :
    (5 ≤ b ∧ 6 ≤ c) ∨ 7 ≤ b ∨ (1 ≤ a ∧ 6 ≤ b ∧ 5 ≤ c) ∨
    (2 ≤ a ∧ 6 ≤ c) ∨ (3 ≤ a ∧ 4 ≤ c) ∨
    (3 ≤ a ∧ 2 ≤ b ∧ 3 ≤ c) ∨ (3 ≤ a ∧ 3 ≤ b) ∨ 4 ≤ a := by omega

#print axioms allocation_table
#print axioms total_cap
#print axioms split_boundary
#print axioms fc_profiles_force
end FranklSixDeficit
