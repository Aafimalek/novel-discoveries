import Capture

namespace SixPhase

private theorem shifted_even (i x q : Nat) (even : x%2=0) (high : i ≤ x) :
    step i (x+2*q) = step i x+q := by unfold step; (repeat' split) <;> omega

private theorem shifted_odd (i x q : Nat) (odd : x%2=1) :
    step i (x+2*q) = x+i+2*q := by unfold step; split <;> omega

/-- The first even-value update consumes one binary digit of a shift.
Taking the base large ensures that the half-difference uses its upper branch. -/
private theorem first_fold (n x : Nat) (large : n+3 ≤ x) :
    ∃ t, 1 ≤ t ∧ t ≤ 3 ∧ ∀ q, jump n (x+2*q) t = jump n x t+q := by
  by_cases e : x%2=0
  · refine ⟨1,by decide,by decide,fun q => ?_⟩
    exact shifted_even _ _ _ e (by omega)
  · by_cases e2 : (x+(n+1))%2=0
    · refine ⟨2,by decide,by decide,fun q => ?_⟩
      have odd : x%2=1 := by omega
      have first : step (n+1) x = x+(n+1) := by simp [step,odd]
      simp only [jump,shifted_odd _ _ _ odd,first]
      exact shifted_even _ _ _ e2 (by omega)
    · refine ⟨3,by decide,by decide,fun q => ?_⟩
      have odd : x%2=1 := by omega
      have odd2 : (x+(n+1))%2=1 := by omega
      have first : step (n+1) x = x+(n+1) := by simp [step,odd]
      have second : step (n+2) (x+(n+1)) = x+(n+1)+(n+2) := by simp [step,odd2]
      simp only [jump,shifted_odd _ _ _ odd,first,shifted_odd _ _ _ odd2,second]
      exact shifted_even _ _ _ (by omega) (by omega)

/-- A tail of every binary progression maps onto a consecutive tail. -/
theorem release (k n r : Nat) :
    ∃ t b skip, t ≤ 3*k ∧ ∀ q, jump n (r+2^k*(skip+q)) t = b+q := by
  induction k generalizing n r with
  | zero => exact ⟨0,r,0,by decide,fun q => by simp [jump]⟩
  | succ k ih =>
    let c := n+3
    let stride := 2^(k+1)
    let x := r+stride*c
    have pos : 0 < stride := Nat.pow_pos (by decide)
    have ge := Nat.le_mul_of_pos_left c pos
    obtain ⟨u,_,hu,foldShift⟩ := first_fold n x (by dsimp [x,c] at *; omega)
    obtain ⟨t,b,skip,ht,shift⟩ := ih (n+u) (jump n x u)
    refine ⟨u+t,b,c+skip,by omega,fun q => ?_⟩
    have rearr : r+2^(k+1)*(c+skip+q) = x+2*(2^k*(skip+q)) := by
      dsimp [x,stride]
      rw [Nat.add_assoc c skip q,Nat.mul_add,Nat.add_assoc,Nat.pow_succ]
      ac_rfl
    rw [rearr,split_jump,foldShift,shift]

private theorem lift_high (n t y : Nat) : ∃ x, y ≤ x ∧ jump n x t = y := by
  induction t generalizing n with
  | zero => exact ⟨y,by omega,rfl⟩
  | succ t ih =>
    obtain ⟨z,hz,hit⟩ := ih (n+1)
    let x := (n+1)+2*z+(n+1)%2
    have pre : step (n+1) x = z := by unfold step x; split <;> omega
    exact ⟨x,by dsimp [x]; omega,by change jump (n+1) (step (n+1) x) t = y; rw [pre,hit]⟩

/-- Every orbit, including a hypothetical nonmerging one, can be joined by
arbitrarily large seeds in every prescribed residue class modulo a power of two. -/
theorem every_basin_hits_progressions (v k r T : Nat) :
    ∃ s q i, T < s ∧ s = r+2^k*q ∧ orbit s i = orbit v i := by
  obtain ⟨t,b,skip,_,shift⟩ := release k 1 r
  let u := T+b+1
  let m := 1+t+u+1
  let target := orbit v (t+u+1)
  let y := m+2*target+m%2
  have last : step m y = target := by unfold step y; split <;> omega
  obtain ⟨x,hx,hit⟩ := lift_high (1+t) u y
  let q := x-b
  let s := r+2^k*(skip+q)
  have offset : b+q=x := by dsimp [q,m,u,y] at *; omega
  have first : orbit s t = x := by
    have p := advance s 0 t
    simp only [Nat.zero_add,orbit] at p
    exact p.trans ((shift q).trans offset)
  have second : orbit s (t+u)=y := by rw [advance,first,Nat.add_comm t 1]; exact hit
  have ge := Nat.le_mul_of_pos_left (skip+q) (Nat.pow_pos (by decide : 0<2) : 0<2^k)
  refine ⟨s,skip+q,t+u+1,by dsimp [s,q,y,m,u] at *; omega,rfl,?_⟩
  change step (t+u+2) (orbit s (t+u)) = target
  rw [second,show t+u+2=m by dsimp [m]; omega,last]

end SixPhase

#print axioms SixPhase.every_basin_hits_progressions
