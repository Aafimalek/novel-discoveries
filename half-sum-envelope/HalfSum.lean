import Std

/-! An affine bound for OEIS A400485, including transients for arbitrary starts. -/
namespace HalfSum

set_option maxRecDepth 20000

/-- One step from index n to index n+1. -/
def step (n x : Nat) : Nat :=
  if (x+n+1)%2 = 0 then (x+n+1)/2 else x+n+1

/-- Extending the stated seed backwards by a zero gives a(1)=1. -/
def a : Nat → Nat
  | 0 => 0
  | n+1 => step n (a n)

def run (n x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => run (n+1) (step n x) t

private def cap (n x r : Nat) : Prop :=
  (if n%2 = 0 then
     if x%2 = 0 then 9*x+38 ≤ 15*n+r else 9*x+77 ≤ 33*n+r
   else
     if x%2 = 0 then 9*x+55 ≤ 21*n+r else 9*x+53 ≤ 24*n+r)

private def loss (n x r : Nat) := if (x+n+1)%2 = 0 then r/2 else r

private theorem propagate {n x r : Nat} (hn : 9 ≤ n) (h : cap n x r) :
    cap (n+1) (step n x) (loss n x r) := by
  unfold cap at *
  unfold step loss
  split at h <;> split at h <;> (repeat' split) <;> omega

private theorem relax {n x r s : Nat} (h : cap n x r) (hrs : r ≤ s) : cap n x s := by
  unfold cap at *
  split at h <;> split at h <;> (repeat' split) <;> omega

private theorem consequence {n x : Nat} (hn : 9 ≤ n) (h : cap n x 0) : 3*x+27 ≤ 11*n := by
  unfold cap at h
  split at h <;> split at h <;> omega

private theorem advance_lower {n x : Nat} (h : n ≤ x) : n+1 ≤ step n x := by
  unfold step
  split <;> omega

theorem lower (n : Nat) : n ≤ a n := by
  induction n with
  | zero => decide
  | succ n ih => exact advance_lower ih

private theorem canonical_cap (k : Nat) : cap (9+k) (a (9+k)) 0 := by
  induction k with
  | zero => unfold cap; decide
  | succ k ih =>
    have hn : 9 ≤ 9+k := Nat.le_add_right _ _
    exact relax (propagate hn ih) (by unfold loss; split <;> decide)

theorem canonical {n : Nat} (hn : 9 ≤ n) : n ≤ a n ∧ 3*a n+27 ≤ 11*n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = 9+k := ⟨n-9,by omega⟩
  exact ⟨lower _, consequence (by omega) (canonical_cap k)⟩

theorem sharp_constants :
    11*8 < 3*a 8+27 ∧ 3*a 42+27 = 11*42 ∧ a 14 = 14 := by decide

private theorem block_cap {n x r : Nat} (hn : 9 ≤ n) (h : cap n x r) :
    cap (n+3) (run n x 3) (r/2) := by
  have h1 := propagate hn h
  have h2 := propagate (n := n+1) (by omega) h1
  have h3 := propagate (n := n+2) (by omega) h2
  apply relax h3
  unfold loss step
  (repeat' split) <;> omega

private theorem erase {t n x r : Nat} (hn : 9 ≤ n) (h : cap n x r) (hr : r < 2^t) :
    cap (n+3*t) (run n x (3*t)) 0 := by
  induction t generalizing n x r with
  | zero =>
    have : r = 0 := by simpa using hr
    subst r
    exact h
  | succ t ih =>
    rw [Nat.pow_succ] at hr
    have h' := ih (n := n+3) (by omega) (block_cap hn h) (by omega : r/2 < 2^t)
    rw [Nat.mul_succ]
    change cap (n+(3*t+3)) (run (n+3) (run n x 3) (3*t)) 0
    rw [show n+(3*t+3) = n+3+3*t by omega]
    exact h'

private theorem keep {n x : Nat} (hn : 9 ≤ n) (h : cap n x 0) (t : Nat) :
    cap (n+t) (run n x t) 0 := by
  induction t generalizing n x with
  | zero => exact h
  | succ t ih =>
    have h' := relax (propagate hn h) (s := 0) (by unfold loss; split <;> decide)
    have h'' := ih (n := n+1) (by omega) h'
    simpa only [Nat.add_assoc, Nat.add_comm 1 t, run] using h''

private theorem run_add (n x u v : Nat) :
    run n x (u+v) = run (n+u) (run n x u) v := by
  induction u generalizing n x with
  | zero => simp [run]
  | succ u ih =>
    rw [Nat.succ_add]
    simpa only [run, Nat.add_assoc, Nat.add_comm 1 u] using ih (n+1) (step n x)

/-- Every initial value enters the same sharp upper bound after a logarithmic transient. -/
theorem arbitrary_start {n x t : Nat} (hn : 9 ≤ n) (ht : 9*x+77 < 2^t) (j : Nat) :
    3*run n x (3*t+j)+27 ≤ 11*(n+3*t+j) := by
  have h : cap n x (9*x+77) := by unfold cap; (repeat' split) <;> omega
  rw [run_add]
  exact consequence (by omega : 9 ≤ n+3*t+j)
    (keep (by omega : 9 ≤ n+3*t) (erase hn h ht) j)

/- A block of four steps realizes the upper cycle of parity states.
   The defect 15n-9x-38 falls by a factor of four across the block. -/
private theorem hit {h n x : Nat} (hn : n%2 = 0)
    (hx : 9*x+38+4*4^h = 15*n) :
    3*run n x (4*h+2)+27 = 11*(n+4*h+2) := by
  induction h generalizing n x with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at hx
    simp only [Nat.mul_zero, Nat.add_zero, run, step]
    (repeat' split) <;> omega
  | succ h ih =>
    rw [Nat.pow_succ] at hx
    let y := (x+5*n+14)/4
    have hy : run n x 4 = y := by
      simp only [run, step, y]
      (repeat' split) <;> omega
    have rel : 9*y+38+4*4^h = 15*(n+4) := by dsimp [y]; omega
    have h' := ih (n := n+4) (by omega) rel
    rw [show 4*(h+1)+2 = 4+(4*h+2) by omega, run_add, hy]
    omega

private theorem pow4_mod3 (h : Nat) : 4^h % 3 = 1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- Starting just two above the lower edge can attain exact equality after arbitrarily
many steps, at the explicit increasing family of restart indices. -/
theorem restart_equality (h : Nat) :
    let n := (28+2*4^h)/3
    3*run n (n+2) (4*h+2)+27 = 11*(n+4*h+2) := by
  dsimp only
  have hr := pow4_mod3 h
  apply hit <;> omega

/-- Every smaller rational slope is exceeded by a restart x=n+2, with both
the starting index and the elapsed time arbitrarily large. -/
theorem restart_slope {p q : Nat} (hs : 3*p < 11*q) (T : Nat) :
    ∃ n j : Nat, T ≤ n ∧ T ≤ j ∧ p*(n+j) < q*run n (n+2) j := by
  let h := 3*T+27*q+1
  let n := (28+2*4^h)/3
  let j := 4*h+2
  have hg (t : Nat) : t+1 ≤ 4^t := by
    induction t with
    | zero => decide
    | succ t ih => rw [Nat.pow_succ]; omega
  have hn : T ≤ n := by have := hg h; dsimp [n,h] at *; omega
  have hj : T ≤ j := by dsimp [j,h]; omega
  have hbig : 27*q < n+j := by dsimp [j,h]; omega
  refine ⟨n,j,hn,hj,?_⟩
  let N := n+j
  let y := run n (n+2) j
  have eq : 3*y+27 = 11*N := by
    simpa only [y,N,n,j,Nat.add_assoc] using restart_equality h
  have mulEq := congrArg (q * ·) eq
  have hbound := Nat.mul_le_mul_right N (show 3*p+1 ≤ 11*q by omega)
  rw [Nat.add_mul, Nat.one_mul] at hbound
  rw [Nat.mul_add] at mulEq
  have l : q*(3*y) = 3*(q*y) := by ac_rfl
  have r : q*(11*N) = 11*q*N := by ac_rfl
  rw [l,r,Nat.mul_comm q 27] at mulEq
  rw [Nat.mul_assoc 3 p N] at hbound
  change 27*q < N at hbig
  change p*N < q*y
  omega

end HalfSum

#print axioms HalfSum.canonical
#print axioms HalfSum.sharp_constants
#print axioms HalfSum.arbitrary_start
#print axioms HalfSum.restart_equality
#print axioms HalfSum.restart_slope
