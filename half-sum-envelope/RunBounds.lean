import Peaks

namespace HalfSum

/-- A long run forces an exponential lower bound on its starting index. -/
theorem run_index_bound {n h : Nat} (hn : 40 ≤ n) (b : blocks n (h+1)) :
    4*4^(h+1)+86 ≤ 24*n := by
  obtain ⟨even,w,hw⟩ := (block_divisibility hn h).1 b
  have cap := (canonical (n := n) (by omega)).2
  have lo := lower n
  have dpos : 4 ≤ 33*n-(9*a n+77) := by omega
  -- The defect ends at an integer congruent to one modulo three.
  have powmod (j : Nat) : 4^j%3=1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  have modprod := Nat.mul_mod (2*4^(h+1)) w 3
  have mod2 := Nat.mul_mod 2 (4^(h+1)) 3
  rw [powmod] at mod2
  rw [mod2] at modprod
  have large : 2 ≤ w := by
    by_cases small : w=0 ∨ w=1
    · rcases small with rfl | rfl <;> simp at hw modprod <;> omega
    · omega
  have ge := Nat.mul_le_mul_left (2*4^(h+1)) large
  have mult : (2*4^(h+1))*2=4*4^(h+1) := by
    change (2*4^(h+1))*2=(2*2)*4^(h+1); ac_rfl
  rw [mult,← hw] at ge
  have odd : a n %2=1 := by
    have par : (2*4^(h+1))*w=2*(4^(h+1)*w) := Nat.mul_assoc _ _ _
    rw [par] at hw
    omega
  omega

/-- Exclude the exact alternating affine orbit on both index parities. -/
theorem avoids_alternation_line {n : Nat} (hn : 9 ≤ n) :
    (n%2=0 → a n+7 ≠ 3*n) ∧ (n%2=1 → a n+5 ≠ 2*n) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=9+k := ⟨n-9,by omega⟩
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    let m := 9+k
    have lo := lower m
    have hi := (canonical (n := m) (by dsimp [m]; omega)).2
    have next : a (m+1) = step m (a m) := rfl
    change (m%2=0 → a m+7 ≠ 3*m) ∧ (m%2=1 → a m+5 ≠ 2*m) at ih
    change ((m+1)%2=0 → a (m+1)+7 ≠ 3*(m+1)) ∧
      ((m+1)%2=1 → a (m+1)+5 ≠ 2*(m+1))
    unfold step at next
    split at next <;> constructor <;> intro hp eq <;> omega

private def distance (n : Nat) := (3*n-(a n+7))+(a n+7-3*n)

/-- If neither of two successive even-index pairs is HH, an update two
steps into the window begins HR, which halves the affine distance. -/
private theorem shrink_distance {n : Nat} (even : n%2=0)
    (h0 : ¬(halves n ∧ halves (n+1))) (h2 : ¬(halves (n+2) ∧ halves (n+3))) :
    2*distance (n+4) = distance (n+2) := by
  have s1 : a (n+1) = step n (a n) := rfl
  have s2 : a (n+2) = step (n+1) (a (n+1)) := rfl
  have s3 : a (n+3) = step (n+2) (a (n+2)) := rfl
  have s4 : a (n+4) = step (n+3) (a (n+3)) := rfl
  unfold step halves distance at *
  split at s1 <;> split at s2 <;> split at s3 <;> split at s4 <;> omega

private theorem halved_distance (n h : Nat) (even : n%2=0)
    (none : ∀ j, j ≤ h → ¬(halves (n+2*j) ∧ halves (n+2*j+1))) :
    2^h*distance (n+2*h+2) = distance (n+2) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have prev := ih (fun j hj => none j (by omega))
    have eq := shrink_distance (n := n+2*h) (by omega) (none h (by omega))
      (by simpa only [Nat.mul_succ,Nat.add_assoc] using none (h+1) (by omega))
    rw [Nat.pow_succ,Nat.mul_assoc]
    rw [show n+2*(h+1)+2=n+2*h+4 by omega,eq,prev]

/-- Double halvings at even indices recur within logarithmic windows on seed one. -/
theorem double_halves_recur {n h : Nat} (hn : 40 ≤ n) (even : n%2=0)
    (power : 3*(n+2) < 2^h) :
    ∃ j, j ≤ h ∧ halves (n+2*j) ∧ halves (n+2*j+1) := by
  apply Classical.byContradiction
  intro absent
  have none (j : Nat) (hj : j ≤ h) : ¬(halves (n+2*j) ∧ halves (n+2*j+1)) :=
    fun pair => absent ⟨j,hj,pair⟩
  have eq := halved_distance n h even none
  let m := n+2*h+2
  have neq := (avoids_alternation_line (n := m) (by dsimp [m]; omega)).1 (by dsimp [m]; omega)
  have pos : 0 < distance m := by unfold distance; omega
  have lowerBound := Nat.le_mul_of_pos_right (2^h) pos
  change 2^h ≤ 2^h*distance (n+2*h+2) at lowerBound
  rw [eq] at lowerBound
  have hi := (canonical (n := n+2) (by omega)).2
  unfold distance at lowerBound
  omega

/-- Correctness of the tail-recursive evaluator used by the large-orbit replay. -/
theorem run_original (n t : Nat) : run n (a n) t = a (n+t) := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    change run (n+1) (a (n+1)) t = _
    rw [ih,show n+1+t=n+(t+1) by omega]

private theorem end_from_value {n x y : Nat} (t : Nat)
    (start : a n = x) (computed : run n x t = y) : a (n+t) = y := by
  rw [← run_original n t, start, computed]

/-- The three starting values are obtained by the complete seed-one replays.
All implications from those values are kernel-checked here. -/
theorem records_from_values
    (h14 : a 182842696 = 551118563)
    (h15 : a 4940022444 = 11193746087)
    (h16 : a 15789912388 = 24491044223) :
    blocks 182842696 14 ∧ blocks 4940022444 15 ∧ blocks 15789912388 16 ∧
    a 182842752 = 670423415 ∧ a 4940022504 = 18113415833 ∧ a 15789912452 = 57896345641 := by
  refine ⟨(block_divisibility (n := 182842696) (by decide) 13).2 ?_,
    (block_divisibility (n := 4940022444) (by decide) 14).2 ?_,
    (block_divisibility (n := 15789912388) (by decide) 15).2 ?_, ?_, ?_, ?_⟩
  · rw [h14]; decide
  · rw [h15]; decide
  · rw [h16]; decide
  · exact end_from_value (n := 182842696) (x := 551118563) (y := 670423415) 56 h14 (by decide +kernel)
  · exact end_from_value (n := 4940022444) (x := 11193746087) (y := 18113415833) 60 h15 (by decide +kernel)
  · exact end_from_value (n := 15789912388) (x := 24491044223) (y := 57896345641) 64 h16 (by decide +kernel)

end HalfSum

#print axioms HalfSum.run_index_bound
#print axioms HalfSum.avoids_alternation_line
#print axioms HalfSum.double_halves_recur
#print axioms HalfSum.records_from_values
