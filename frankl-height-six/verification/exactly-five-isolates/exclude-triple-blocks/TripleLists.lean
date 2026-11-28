import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

namespace FranklFiveTriple

/-- Five singleton masks followed by the possible four-singleton,
three-singleton plus double, and one-missing-coordinate lists. -/
def masks : Array (List Nat) := #[
  [1, 2, 4, 8, 16],
  [2, 4, 8, 16],
  [1, 4, 8, 16],
  [1, 2, 8, 16],
  [1, 2, 4, 16],
  [1, 2, 4, 8],
  [4, 8, 16, 3],
  [2, 8, 16, 5],
  [2, 4, 16, 9],
  [2, 4, 8, 17],
  [1, 8, 16, 6],
  [1, 4, 16, 10],
  [1, 4, 8, 18],
  [1, 2, 16, 12],
  [1, 2, 8, 20],
  [1, 2, 4, 24],
  [1, 3, 5, 9, 17],
  [2, 3, 6, 10, 18],
  [4, 5, 6, 12, 20],
  [8, 9, 10, 12, 24],
  [16, 17, 18, 20, 24]
]

def outcomes (A B : List Nat) : List Nat :=
  ((A.flatMap fun a => B.map fun b => a &&& b).filter (· != 0)).eraseDups

set_option maxRecDepth 10000 in
set_option maxHeartbeats 700000 in
theorem strong_masks_meet_three :
    ∀ i j : Fin 21, 3 ≤ (outcomes masks[i.val]! masks[j.val]!).length := by
  decide

/-- Numerical rank-score consequences for the outside-isolate slices.
The trace-closure conditions supplying the hypotheses are written. -/
theorem boundary_slice_score (z l e b c : Nat)
    (hz : z ≤ 1) (hl : l ≤ 5) (he : e ≤ 10)
    (hpair : e ≤ b + 3)
    (hempty : z = 1 → c = 5)
    (hall : l = 5 → b = 10)
    (hcase : z = 0 → c = 5 ∨ (l ≤ 1 ∧ e ≤ 4 ∧ 3 ≤ c) ∨ (l = 0 ∧ e = 0)) :
    5*z + 3*l + e ≤ 5 + b + 3*c := by
  by_cases h : z = 1
  · have hc := hempty h
    by_cases h' : l = 5
    · have hb := hall h'
      omega
    · omega
  · have hz0 : z = 0 := by omega
    rcases hcase hz0 with hc | hsmall | hl0 <;> omega

/-- Pick one isolate covered by each nonempty weak list. -/
theorem six_representatives_repeat (f : Fin 6 → Fin 5) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  by_contra hx
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hx ⟨i,j,hne,hij⟩
  have hh := Fintype.card_le_of_injective f hinj
  simp at hh

#print axioms six_representatives_repeat
#print axioms strong_masks_meet_three
#print axioms boundary_slice_score
end FranklFiveTriple
