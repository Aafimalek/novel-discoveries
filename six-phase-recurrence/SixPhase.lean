import Std

namespace SixPhase

/-- Update ending at index n. The two truncated differences sum to |x-n|. -/
def step (n x : Nat) : Nat :=
  if x%2 = 1 then x+n else ((x-n)+(n-x))/2

def a : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => step (n+2) (a (n+1))

private theorem cycle (k : Nat) (start : a (6*k+6) = 2*k) :
    a (6*k+7) = 2*k+3 ∧ a (6*k+8) = 8*k+11 ∧
    a (6*k+9) = 14*k+20 ∧ a (6*k+10) = 4*k+5 ∧
    a (6*k+11) = 10*k+16 ∧ a (6*k+12) = 2*k+2 := by
  have one : a (6*k+7) = 2*k+3 := by
    change step _ (a (6*k+6)) = _
    rw [start]; unfold step; split <;> omega
  have two : a (6*k+8) = 8*k+11 := by
    change step _ (a (6*k+7)) = _
    rw [one]; unfold step; split <;> omega
  have three : a (6*k+9) = 14*k+20 := by
    change step _ (a (6*k+8)) = _
    rw [two]; unfold step; split <;> omega
  have four : a (6*k+10) = 4*k+5 := by
    change step _ (a (6*k+9)) = _
    rw [three]; unfold step; split <;> omega
  have five : a (6*k+11) = 10*k+16 := by
    change step _ (a (6*k+10)) = _
    rw [four]; unfold step; split <;> omega
  have six : a (6*k+12) = 2*k+2 := by
    change step _ (a (6*k+11)) = _
    rw [five]; unfold step; split <;> omega
  exact ⟨one,two,three,four,five,six⟩

theorem start_phase (k : Nat) : a (6*k+6) = 2*k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have next := (cycle k ih).2.2.2.2.2
    simpa only [Nat.mul_succ, Nat.add_assoc] using next

theorem six_phases (k : Nat) :
    a (6*k+6) = 2*k ∧ a (6*k+7) = 2*k+3 ∧ a (6*k+8) = 8*k+11 ∧
    a (6*k+9) = 14*k+20 ∧ a (6*k+10) = 4*k+5 ∧ a (6*k+11) = 10*k+16 := by
  have ⟨h1,h2,h3,h4,h5,_⟩ := cycle k (start_phase k)
  exact ⟨start_phase k,h1,h2,h3,h4,h5⟩

theorem sharp_bounds {n : Nat} (hn : 6 ≤ n) : n ≤ 3*a n+6 ∧ 3*a n+3 ≤ 7*n := by
  let k := (n-6)/6
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := six_phases k
  have low : 6*k+6 ≤ n := by dsimp [k]; omega
  have high : n ≤ 6*k+11 := by dsimp [k]; omega
  have cases : n=6*k+6 ∨ n=6*k+7 ∨ n=6*k+8 ∨ n=6*k+9 ∨ n=6*k+10 ∨ n=6*k+11 := by omega
  rcases cases with h|h|h|h|h|h <;> rw [h] <;> omega

theorem attained (k : Nat) :
    3*a (6*k+6)+6 = 6*k+6 ∧ 3*a (6*k+9)+3 = 7*(6*k+9) := by
  obtain ⟨h0,_,_,h3,_,_⟩ := six_phases k
  omega

theorem oeis_bounds {n : Nat} (hn : 7 ≤ n) : n ≤ 6*a n ∧ 3*a n ≤ 7*n := by
  have b := sharp_bounds (n := n) (by omega)
  by_cases h : 12 ≤ n
  · omega
  · have : n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 := by omega
    rcases this with h|h|h|h|h <;> subst n <;> decide

end SixPhase

#print axioms SixPhase.six_phases
#print axioms SixPhase.sharp_bounds
#print axioms SixPhase.attained
#print axioms SixPhase.oeis_bounds
