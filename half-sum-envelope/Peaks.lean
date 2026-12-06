import HalfSum

namespace HalfSum

/-- Integer numerator of the distance to 11/3, in units of 1/(3n). -/
def gap (n : Nat) := 11*n - 3*a n

private def defect (n : Nat) := 33*n - (9*a n+77)

/-- Whether the update ending at i+1 takes the halving branch. -/
def halves (i : Nat) : Prop := (a i+i+1)%2 = 0

def peakBlock (n : Nat) : Prop :=
  halves n ∧ halves (n+1) ∧ ¬ halves (n+2) ∧ ¬ halves (n+3)

def blocks (n : Nat) : Nat → Prop
  | 0 => True
  | k+1 => blocks n k ∧ peakBlock (n+4*k)

private theorem gap_eq {n : Nat} (hn : 9 ≤ n) :
    3*gap n = defect n+77 := by
  have := (canonical hn).2
  unfold gap defect
  omega

private theorem four {n : Nat} (hn : 40 ≤ n) :
    (peakBlock n → 4*defect (n+4) = defect n) ∧
    (¬peakBlock n → n+4 ≤ defect (n+4)) := by
  have bound (j : Nat) : 3*a (n+j)+27 ≤ 11*(n+j) := (canonical (by omega)).2
  have b0 := bound 0
  simp only [Nat.add_zero] at b0
  have b1 := bound 1
  have b2 := bound 2
  have b4 := bound 4
  have s1 : a (n+1) = step n (a n) := rfl
  have s2 : a (n+2) = step (n+1) (a (n+1)) := rfl
  have s3 : a (n+3) = step (n+2) (a (n+2)) := rfl
  have s4 : a (n+4) = step (n+3) (a (n+3)) := rfl
  unfold peakBlock halves defect step at *
  split at s1 <;> split at s2 <;> split at s3 <;> split at s4 <;> constructor <;> intro h <;> omega

private theorem shrink {n h : Nat} (hn : 40 ≤ n) (hb : blocks n h) :
    4^h*defect (n+4*h) = defect n := by
  induction h with
  | zero => simp
  | succ h ih =>
    obtain ⟨old, last⟩ := hb
    have stepEq := (four (n := n+4*h) (by omega)).1 last
    rw [Nat.pow_succ, Nat.mul_succ 4 h, ← Nat.add_assoc, Nat.mul_assoc, stepEq, ih old]

private theorem extractBlocks {n h : Nat} (hn : 40 ≤ n)
    (hd : 4^h*defect (n+4*h) < n) : blocks n h := by
  induction h with
  | zero => trivial
  | succ h ih =>
    rw [Nat.pow_succ, Nat.mul_succ 4 h, ← Nat.add_assoc, Nat.mul_assoc] at hd
    have pos : 0 < 4^h := Nat.pow_pos (by decide)
    have small := Nat.le_mul_of_pos_left (4*defect (n+4*h+4)) pos
    have dichotomy := four (n := n+4*h) (by omega)
    have last : peakBlock (n+4*h) := by
      apply Classical.byContradiction
      intro bad
      have := dichotomy.2 bad
      omega
    rw [dichotomy.1 last] at hd
    exact ⟨ih hd, last⟩

/-- Reciprocal-integer precisions are cofinal among positive precisions. -/
def nearCeiling : Prop := ∀ k T : Nat, ∃ n, T ≤ n ∧ k*gap n < n

theorem original_iff_blocks :
    nearCeiling ↔ ∀ h T : Nat, ∃ n, T ≤ n ∧ blocks n h := by
  constructor
  · intro near h T
    obtain ⟨m, hm, close⟩ := near (6*4^h) (2*(T+4*h+40))
    let n := m-4*h
    have he : m = n+4*h := by dsimp [n]; omega
    have old := gap_eq (n := m) (by omega)
    have le : defect m ≤ 3*gap m := by omega
    have scaled := Nat.mul_le_mul_left (4^h) le
    have hc : 2*(4^h*(3*gap m)) < m := by
      have rearr : 2*(4^h*(3*gap m)) = (2*3)*4^h*gap m := by ac_rfl
      rw [rearr]
      exact close
    refine ⟨n, by dsimp [n]; omega, extractBlocks (by dsimp [n]; omega) ?_⟩
    rw [← he]
    omega
  · intro recur k T
    let h := 66*k+1
    have grows (j : Nat) : j+1 ≤ 4^j := by
      induction j with
      | zero => decide
      | succ j ih => rw [Nat.pow_succ]; omega
    obtain ⟨n, hn, hb⟩ := recur h (T+77*k+40)
    let m := n+4*h
    have eq : 4^h*defect m = defect n := shrink (by omega) hb
    have power := grows h
    have hk : 66*k ≤ 4^h := Nat.le_trans (by dsimp only [h]; omega : 66*k ≤ h+1) power
    have mul := Nat.mul_le_mul_right (defect m) hk
    have du : defect n ≤ 33*n := Nat.sub_le _ _
    rw [Nat.mul_assoc] at mul
    have g := congrArg (k * ·) (gap_eq (n := m) (by dsimp [m]; omega))
    rw [Nat.mul_add] at g
    have rearr : k*(3*gap m) = 3*(k*gap m) := by ac_rfl
    rw [rearr, Nat.mul_comm k 77] at g
    exact ⟨m, by dsimp [m]; omega, by dsimp only [m] at *; omega⟩

private theorem residue_swap {n x d : Nat} (hn : n%2=0) (hd : d+9*x+77=33*n) :
    (x+3*n+5)%8=0 ↔ 8 ∣ d := by omega

private theorem block_residue {n : Nat} (hn : 40 ≤ n) :
    (peakBlock n ↔ n%2=0 ∧ 8 ∣ defect n) ∧
    (peakBlock n → 2 ∣ defect (n+4)) := by
  have b0 := (canonical (n := n) (by omega)).2
  have b4 := (canonical (n := n+4) (by omega)).2
  have hd : defect n+9*a n+77=33*n := by unfold defect; omega
  have forward (block : peakBlock n) :
      n%2=0 ∧ 8 ∣ defect n ∧ 2 ∣ defect (n+4) := by
    obtain ⟨p,q,r,s⟩ := block
    have v1 : a (n+1) = (a n+n+1)/2 := ite_eq_left p
    have v2 : a (n+2) = (a (n+1)+(n+1)+1)/2 := ite_eq_left q
    have v3 : a (n+3) = a (n+2)+(n+2)+1 := ite_eq_right r
    have v4 : a (n+4) = a (n+3)+(n+3)+1 := ite_eq_right s
    unfold halves at p q r s
    have even : n%2=0 := by omega
    exact ⟨even,(residue_swap even hd).mp (by omega),by unfold defect; omega⟩
  refine ⟨⟨fun b => ⟨(forward b).1,(forward b).2.1⟩,?_⟩,fun b => (forward b).2.2⟩
  rintro ⟨even,dvd⟩
  have mod8 := (residue_swap even hd).mpr dvd
  have p : halves n := by unfold halves; omega
  have v1 : a (n+1) = (a n+n+1)/2 := ite_eq_left p
  have q : halves (n+1) := by unfold halves; omega
  have v2 : a (n+2) = (a (n+1)+(n+1)+1)/2 := ite_eq_left q
  have r : ¬ halves (n+2) := by unfold halves; omega
  have v3 : a (n+3) = a (n+2)+(n+2)+1 := ite_eq_right r
  exact ⟨p,q,r,by unfold halves; omega⟩

/-- A positive-length peak run can be recognized at its starting index alone. -/
theorem block_divisibility {n : Nat} (hn : 40 ≤ n) (h : Nat) :
    blocks n (h+1) ↔ n%2=0 ∧ 2*4^(h+1) ∣ (33*n-(9*a n+77)) := by
  change blocks n (h+1) ↔ n%2=0 ∧ 2*4^(h+1) ∣ defect n
  constructor
  · intro allBlocks
    have last := allBlocks.2
    have residue := block_residue (n := n+4*h) (by omega)
    have parity := (residue.1.mp last).1
    obtain ⟨w,hw⟩ := residue.2 last
    have eq := shrink hn allBlocks
    rw [Nat.mul_succ 4 h, ← Nat.add_assoc, hw] at eq
    refine ⟨by omega, w, ?_⟩
    rw [← eq]; ac_rfl
  · induction h with
    | zero =>
      intro h
      exact ⟨trivial, (block_residue hn).1.mpr h⟩
    | succ h ih =>
      rintro ⟨even,w,hw⟩
      let P := 4^(h+1)
      have eq : defect n = (2*(P*4))*w := hw
      have old : blocks n (h+1) := ih ⟨even,4*w,by change defect n = (2*P)*(4*w); rw [eq]; ac_rfl⟩
      have balance := shrink hn old
      change P*defect (n+4*(h+1)) = defect n at balance
      have castEq : (2*(P*4))*w = P*(8*w) := by
        change (2*(P*4))*w = P*((2*4)*w); ac_rfl
      rw [eq,castEq] at balance
      have pos : 0 < P := Nat.pow_pos (by decide)
      exact ⟨old,(block_residue (n := n+4*(h+1)) (by omega)).1.mpr
        ⟨by omega,w,Nat.eq_of_mul_eq_mul_left pos balance⟩⟩

private theorem halving_run (n h : Nat) (allH : ∀ i, i < h → halves (n+i)) :
    2^h*(a (n+h)-(n+h)+1) = a n-n+1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have old := ih (fun i hi => allH i (by omega))
    have last := allH h (by omega)
    have val : a (n+h+1) = (a (n+h)+(n+h)+1)/2 := ite_eq_left last
    have low := lower (n+h)
    unfold halves at last
    have eq : 2*(a (n+h+1)-(n+h+1)+1) = a (n+h)-(n+h)+1 := by omega
    rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.add_assoc n h 1, eq, old]

/-- A nearly unit upward jump always occurs within a logarithmic window.
The scaled inequality is r(m+1)-r(m) >= 1-4/(m+1) for r(m)=a(m)/m. -/
theorem recurrent_jumps {n h : Nat} (hn : 9 ≤ n) (hp : 3*n < 2^h) :
    ∃ m, n ≤ m ∧ m < n+h ∧
      (m+1)*a m + m*(m+1) ≤ m*a (m+1)+4*m := by
  have occurs : ∃ i, i < h ∧ ¬halves (n+i) := by
    apply Classical.byContradiction
    intro none
    have allH (i : Nat) (hi : i<h) : halves (n+i) := by
      apply Classical.byContradiction
      exact fun no => none ⟨i,hi,no⟩
    have eq := halving_run n h allH
    have bound := (canonical hn).2
    have large := Nat.le_mul_of_pos_right (2^h) (Nat.succ_pos (a (n+h)-(n+h)))
    change 2^h ≤ 2^h*(a (n+h)-(n+h)+1) at large
    rw [eq] at large
    omega
  obtain ⟨i,hi,no⟩ := occurs
  let m := n+i
  have val : a (m+1) = a m+(m+1) := by
    change step m (a m) = _
    change ¬(a m+m+1)%2 = 0 at no
    unfold step; rw [ite_eq_right no, Nat.add_assoc]
  have bound := (canonical (n := m) (by dsimp [m]; omega)).2
  refine ⟨m, by dsimp [m]; omega, by dsimp [m]; omega, ?_⟩
  rw [val, Nat.mul_add m (a m) (m+1), Nat.add_mul m 1 (a m), Nat.one_mul]
  omega

set_option maxRecDepth 100000 in
/-- A directly kernel-evaluated witness on the original orbit. -/
theorem finite_peak : a 12414 = 45509 := by decide +kernel

end HalfSum

#print axioms HalfSum.original_iff_blocks
#print axioms HalfSum.finite_peak
#print axioms HalfSum.recurrent_jumps
#print axioms HalfSum.block_divisibility
