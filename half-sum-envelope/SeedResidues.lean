import RunBounds

namespace HalfSum

private theorem first_division (n x : Nat) :
    ∃ t, 1 ≤ t ∧ t ≤ 3 ∧ ∀ q, run n (x+2*q) t = run n x t+q := by
  by_cases first : (x+n+1)%2=0
  · refine ⟨1,by decide,by decide,fun q => ?_⟩
    simp only [run,step]; (repeat' split) <;> omega
  · by_cases second : (x+n+1+(n+1)+1)%2=0
    · refine ⟨2,by decide,by decide,fun q => ?_⟩
      simp only [run,step]; (repeat' split) <;> omega
    · refine ⟨3,by decide,by decide,fun q => ?_⟩
      simp only [run,step]; (repeat' split) <;> omega

/-- At the kth halving of the seed-one itinerary the full progression of
initial values 1+2^k q maps onto consecutive values, starting at a(1+t). -/
theorem seed_progression (k : Nat) :
    ∃ t, t ≤ 3*k ∧ ∀ q, run 1 (1+2^k*q) t = a (1+t)+q := by
  induction k with
  | zero => exact ⟨0,by decide,fun q => by simp [run]; rfl⟩
  | succ k ih =>
    obtain ⟨t,ht,shift⟩ := ih
    obtain ⟨u,_,hu,localShift⟩ := first_division (1+t) (a (1+t))
    refine ⟨t+u,by omega,fun q => ?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,run_add,shift,localShift,run_original,Nat.add_assoc]

private theorem high_preimages (n t y : Nat) (hy : n+t ≤ y) :
    ∃ x, y ≤ x ∧ run n x t = y := by
  induction t generalizing n with
  | zero => exact ⟨y,by omega,rfl⟩
  | succ t ih =>
    obtain ⟨z,hz,hit⟩ := ih (n+1) (by omega)
    let x := 2*z-(n+1)
    have eq : step n x = z := by unfold step x; split <;> omega
    exact ⟨x,by dsimp [x]; omega,by change run (n+1) (step n x) t = y; rw [eq,hit]⟩

private theorem alternating (m j : Nat) (hm : 5 ≤ m) (odd : m%2=1) :
    run m (2*m-5) (2*j) = 2*(m+2*j)-5 ∧
    run m (2*m-5) (2*j+1) = 3*(m+2*j+1)-7 := by
  have evenTimes (m j : Nat) (hm : 5 ≤ m) (odd : m%2=1) :
      run m (2*m-5) (2*j) = 2*(m+2*j)-5 := by
    induction j generalizing m with
    | zero => rfl
    | succ j ih =>
      have block : run m (2*m-5) 2 = 2*(m+2)-5 := by
        simp only [run,step]; (repeat' split) <;> omega
      rw [show 2*(j+1)=2+2*j by omega,run_add,block,ih (m+2) (by omega) (by omega)]
      congr 1 <;> omega
  have eq := evenTimes m j hm odd
  refine ⟨eq,?_⟩
  rw [run_add,eq]
  simp only [run,step]; split <;> omega

/-- Every power-of-two residue class containing 1 contains arbitrarily large
initial values that eventually enter the exact alternating affine orbit. -/
theorem alternating_seeds_near_one (k T : Nat) :
    ∃ s L, T < s ∧ 2^k ∣ (s-1) ∧ (1+L)%2=1 ∧
      ∀ j, run 1 s (L+2*j) = 2*(1+L+2*j)-5 ∧
           run 1 s (L+(2*j+1)) = 3*(1+L+2*j+1)-7 := by
  obtain ⟨t,_,shift⟩ := seed_progression k
  let n := 1+t
  let m := 2*(T+a n+n+9)+1
  let u := m-n
  have align : n+u=m := by dsimp [u,m]; omega
  have large : 5 ≤ m := by dsimp [m]; omega
  have odd : m%2=1 := by dsimp [m]; omega
  obtain ⟨x,hx,hit⟩ := high_preimages n u (2*m-5) (by omega)
  let q := x-a n
  let s := 1+2^k*q
  have offset : a n+q=x := by dsimp [q,m] at *; omega
  have atStart : run 1 s t = x := (shift q).trans offset
  have later : run 1 s (t+u) = 2*m-5 := by rw [run_add,atStart]; exact hit
  have index : 1+(t+u)=m := by dsimp [n] at align; omega
  have ge := Nat.le_mul_of_pos_left q (Nat.pow_pos (by decide : 0<2) : 0<2^k)
  refine ⟨s,t+u,by dsimp [s,q,m] at *; omega,⟨q,by dsimp [s]; omega⟩,by rw [index]; exact odd,?_⟩
  intro j
  rw [run_add 1 s (t+u) (2*j),run_add 1 s (t+u) (2*j+1),later,index]
  exact alternating m j large odd

end HalfSum

#print axioms HalfSum.seed_progression
#print axioms HalfSum.alternating_seeds_near_one
