import Boundary

/-!
# The marks of the rows part as arithmetic progressions

Each row of the AW schedule is a run of four-gap blocks whose gap starts form
four arithmetic progressions. This module states this for the literal rows
list `rowsOf` and sets up the pair counts `cross` between such lists.
-/

namespace Golomb.AW
open Golomb

/-- `b, b+s, …, b+(n-1)s`. -/
def ap (b s n : Nat) : List Nat := (List.range n).map (fun i => b + i*s)

/-- Pairs `(x, x+d)` with `x` in the first list and `x+d` in the second. -/
def cross (A B : List Nat) (d : Nat) : Nat := A.countP (fun x => B.contains (x+d))

theorem cross_append_left (A₁ A₂ B : List Nat) (d : Nat) :
    cross (A₁ ++ A₂) B d = cross A₁ B d + cross A₂ B d := by
  simp [cross, List.countP_append]

theorem cross_append_right (A B₁ B₂ : List Nat) (d : Nat) :
    cross A (B₁ ++ B₂) d ≤ cross A B₁ d + cross A B₂ d := by
  unfold cross
  induction A with
  | nil => simp
  | cons x A ih =>
    simp only [List.countP_cons, List.contains_append, Bool.or_eq_true]
    by_cases h1 : B₁.contains (x+d) = true <;> by_cases h2 : B₂.contains (x+d) = true <;>
      simp_all <;> omega

theorem count_eq_cross (Y : List Nat) (d : Nat) : Cut.count Y d = cross Y Y d := rfl

theorem cross_perm {A A' B B' : List Nat} (d : Nat) (hA : A.Perm A') (hB : B.Perm B') :
    cross A B d = cross A' B' d := by
  unfold cross
  rw [hA.countP_eq]
  apply List.countP_congr
  intro x _
  simp [hB.mem_iff]

theorem cross_le_length (A B : List Nat) (d : Nat) : cross A B d ≤ A.length :=
  List.countP_le_length

/-- If every entry of `B` is below `d` plus the least entry of `A`, nothing matches. -/
theorem cross_zero (A B : List Nat) (d : Nat) (far : ∀ x ∈ A, ∀ y ∈ B, y < x + d ∨ x + d < y) :
    cross A B d = 0 := by
  unfold cross
  apply List.countP_eq_zero.mpr
  intro x hx hit
  simp only [List.contains_iff_mem] at hit
  rcases far x hx (x+d) hit with h | h <;> omega

/-! ## Interleaved blocks -/

theorem perm_interleave (n : Nat) (f₀ f₁ f₂ f₃ : Nat → Nat) :
    ((List.range n).flatMap (fun i => [f₀ i, f₁ i, f₂ i, f₃ i])).Perm
      ((List.range n).map f₀ ++ (List.range n).map f₁ ++ (List.range n).map f₂ ++
        (List.range n).map f₃) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.perm_iff_count] at ih ⊢
    intro x
    have := ih x
    simp only [List.range_succ, List.flatMap_append, List.map_append, List.count_append,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.count_cons,
      List.count_nil, List.append_nil] at this ⊢
    omega

theorem fromDiffs_blocks (x c G s n : Nat) (hn : n ≤ s) (rest : List Nat) :
    fromDiffs x (blocks c G s n ++ rest) =
      (List.range n).flatMap (fun i => [x + i*(2*G+s+c), x + i*(2*G+s+c) + G,
        x + i*(2*G+s+c) + G + (s-(i+1)), x + i*(2*G+s+c) + 2*G + (s-(i+1))]) ++
        fromDiffs (x + n*(2*G+s+c)) rest := by
  induction n generalizing rest with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks, List.append_assoc, ih (by omega)]
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc, List.cons_append, List.nil_append, fromDiffs]
    congr 1
    have e1 : x + n*(2*G+s+c) + G + (s-(n+1)) + G = x + n*(2*G+s+c) + 2*G + (s-(n+1)) := by omega
    have e2 : x + n*(2*G+s+c) + G + (s-(n+1)) + G + (c+(n+1)) = x + (n+1)*(2*G+s+c) := by
      rw [Nat.add_mul n 1, Nat.one_mul]; omega
    rw [e2, e1]

/-! ## Rows as four progressions -/

/-- Marks (gap starts) of odd row `a` starting at `x`: the separator and the third
phase share step `4h+3+2a`. -/
def oddRowMarks (h a x : Nat) : List Nat :=
  ap x (4*h+3+2*a) (a+1) ++ ap (x+h+1) (4*h+4+2*a) a ++ ap (x+2*h+2+a) (4*h+4+2*a) a ++
    ap (x+3*h+2+a) (4*h+3+2*a) a

def oddLen (h a : Nat) : Nat := (h+1) + a*(4*h+4+2*a)

/-- Marks of even row `a` starting at `x`. -/
def evenRowMarks (h a x : Nat) : List Nat :=
  ap x (4*h+5+2*a) a ++ ap (x+h+1+a) (4*h+5+2*a) a ++ ap (x+2*h+2+a) (4*h+4+2*a) a ++
    ap (x+3*h+3+2*a) (4*h+4+2*a) (a-1)

def evenLen (h a : Nat) : Nat := (a-1)*(4*h+5+2*a) + 3*h+4+a

theorem ap_succ_front (x s n : Nat) : ap x s (n+1) = x :: ap (x+s) s n := by
  simp only [ap, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left; intro i _; simp [Nat.succ_mul]; omega

theorem oddRow (h a x : Nat) (ha : a ≤ h) (rest : List Nat) :
    (fromDiffs x ([h+1] ++ blocks (h+1) (h+1+a) (h+1) a ++ rest)).Perm
      (oddRowMarks h a x ++ fromDiffs (x + oddLen h a) rest) := by
  have eT : 2*(h+1+a)+(h+1)+(h+1) = 4*h+4+2*a := by omega
  rw [List.append_assoc, List.singleton_append, fromDiffs, fromDiffs_blocks _ _ _ _ _ (by omega), eT]
  have p := perm_interleave a (fun i => x + (h+1) + i*(4*h+4+2*a))
    (fun i => x + (h+1) + i*(4*h+4+2*a) + (h+1+a))
    (fun i => x + (h+1) + i*(4*h+4+2*a) + (h+1+a) + ((h+1)-(i+1)))
    (fun i => x + (h+1) + i*(4*h+4+2*a) + 2*(h+1+a) + ((h+1)-(i+1)))
  have m0 : (List.range a).map (fun i => x + (h+1) + i*(4*h+4+2*a)) = ap (x+h+1) (4*h+4+2*a) a := by
    simp only [ap]; apply List.map_congr_left; intro i _; omega
  have m1 : (List.range a).map (fun i => x + (h+1) + i*(4*h+4+2*a) + (h+1+a)) =
      ap (x+2*h+2+a) (4*h+4+2*a) a := by
    simp only [ap]; apply List.map_congr_left; intro i _; omega
  have m2 : (List.range a).map (fun i => x + (h+1) + i*(4*h+4+2*a) + (h+1+a) + ((h+1)-(i+1))) =
      ap (x+3*h+2+a) (4*h+3+2*a) a := by
    simp only [ap]; apply List.map_congr_left; intro i hi
    have := List.mem_range.mp hi
    rw [show 4*h+4+2*a = (4*h+3+2*a)+1 by omega, Nat.mul_succ]; omega
  have m3 : x :: (List.range a).map (fun i => x + (h+1) + i*(4*h+4+2*a) + 2*(h+1+a) + ((h+1)-(i+1))) =
      ap x (4*h+3+2*a) (a+1) := by
    rw [ap_succ_front]; congr 1
    simp only [ap]; apply List.map_congr_left; intro i hi
    have := List.mem_range.mp hi
    rw [show 4*h+4+2*a = (4*h+3+2*a)+1 by omega, Nat.mul_succ]; omega
  rw [m0, m1, m2] at p
  have eL : x + oddLen h a = x + (h+1) + a*(4*h+4+2*a) := by simp only [oddLen]; omega
  rw [eL, ← List.cons_append]
  apply List.Perm.append _ (List.Perm.refl _)
  refine ((List.perm_cons x).mpr p).trans ?_
  refine List.perm_middle.symm.trans ?_
  refine List.perm_append_comm.trans ?_
  rw [m3]
  simp [oddRowMarks, List.append_assoc]

theorem ap_succ_back (x s n : Nat) : ap x s (n+1) = ap x s n ++ [x + n*s] := by
  simp [ap, List.range_succ]

theorem evenRow (h a x : Nat) (ha : a+1 ≤ h+1) (rest : List Nat) :
    (fromDiffs x (blocks (h+1) (h+1+(a+1)) (h+1+1) a ++
        ([h+1+(a+1), (h+1+1)-(a+1), h+1+(a+1)] ++ rest))).Perm
      (evenRowMarks h (a+1) x ++ fromDiffs (x + evenLen h (a+1)) rest) := by
  have eT : 2*(h+1+(a+1))+(h+1+1)+(h+1) = 4*h+5+2*(a+1) := by omega
  rw [fromDiffs_blocks _ _ _ _ _ (by omega), eT]
  simp only [List.cons_append, List.nil_append, fromDiffs]
  have p := perm_interleave a (fun i => x + i*(4*h+5+2*(a+1)))
    (fun i => x + i*(4*h+5+2*(a+1)) + (h+1+(a+1)))
    (fun i => x + i*(4*h+5+2*(a+1)) + (h+1+(a+1)) + ((h+1+1)-(i+1)))
    (fun i => x + i*(4*h+5+2*(a+1)) + 2*(h+1+(a+1)) + ((h+1+1)-(i+1)))
  have m0 : (List.range a).map (fun i => x + i*(4*h+5+2*(a+1))) ++ [x + a*(4*h+5+2*(a+1))] =
      ap x (4*h+5+2*(a+1)) (a+1) := by
    rw [ap_succ_back]; rfl
  have m1 : (List.range a).map (fun i => x + i*(4*h+5+2*(a+1)) + (h+1+(a+1))) ++
      [x + a*(4*h+5+2*(a+1)) + (h+1+(a+1))] = ap (x+h+1+(a+1)) (4*h+5+2*(a+1)) (a+1) := by
    rw [ap_succ_back]; simp only [ap, List.map_append]
    congr 1
    · apply List.map_congr_left; intro i _; omega
    · simp; omega
  have m2 : (List.range a).map (fun i => x + i*(4*h+5+2*(a+1)) + (h+1+(a+1)) + ((h+1+1)-(i+1))) ++
      [x + a*(4*h+5+2*(a+1)) + (h+1+(a+1)) + ((h+1+1)-(a+1))] =
      ap (x+2*h+2+(a+1)) (4*h+4+2*(a+1)) (a+1) := by
    rw [ap_succ_back]; simp only [ap]
    congr 1
    · apply List.map_congr_left; intro i hi
      have := List.mem_range.mp hi
      rw [show 4*h+5+2*(a+1) = (4*h+4+2*(a+1))+1 by omega, Nat.mul_succ]; omega
    · simp only [List.cons.injEq, and_true]
      rw [show 4*h+5+2*(a+1) = (4*h+4+2*(a+1))+1 by omega, Nat.mul_succ]; omega
  have m3 : (List.range a).map (fun i => x + i*(4*h+5+2*(a+1)) + 2*(h+1+(a+1)) + ((h+1+1)-(i+1))) =
      ap (x+3*h+3+2*(a+1)) (4*h+4+2*(a+1)) (a+1-1) := by
    simp only [ap, Nat.add_sub_cancel]
    apply List.map_congr_left; intro i hi
    have := List.mem_range.mp hi
    rw [show 4*h+5+2*(a+1) = (4*h+4+2*(a+1))+1 by omega, Nat.mul_succ]; omega
  have eL : x + evenLen h (a+1) = x + a*(4*h+5+2*(a+1)) + (h+1+(a+1)) + ((h+1+1)-(a+1)) + (h+1+(a+1)) := by
    simp only [evenLen, Nat.add_sub_cancel]; omega
  rw [eL]
  unfold evenRowMarks
  rw [← m0, ← m1, ← m2, ← m3]
  rw [List.perm_iff_count] at p ⊢
  intro v
  have pv := p v
  simp only [List.count_append, List.count_cons, List.count_nil] at pv ⊢
  omega

def oddAll (h : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | a+1, x => oddRowMarks h (a+1) x ++ oddAll h a (x + oddLen h (a+1))

def oddEnd (h : Nat) : Nat → Nat → Nat
  | 0, x => x
  | a+1, x => oddEnd h a (x + oddLen h (a+1))

def evenAll (h : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | a+1, x => evenRowMarks h (a+1) x ++ evenAll h a (x + evenLen h (a+1))

def evenEnd (h : Nat) : Nat → Nat → Nat
  | 0, x => x
  | a+1, x => evenEnd h a (x + evenLen h (a+1))

theorem oddRowsPerm (h a x : Nat) (ha : a ≤ h) :
    (fromDiffs x (oddRows (h+1) a)).Perm (oddAll h a x ++ [oddEnd h a x, oddEnd h a x + (h+1)]) := by
  induction a generalizing x with
  | zero => simp [oddRows, fromDiffs, oddAll, oddEnd]
  | succ a ih =>
    have r := oddRow h (a+1) x ha (oddRows (h+1) a)
    rw [show [h+1] ++ blocks (h+1) (h+1+(a+1)) (h+1) (a+1) ++ oddRows (h+1) a = oddRows (h+1) (a+1) by
      simp [oddRows]] at r
    refine r.trans ?_
    simp only [oddAll, oddEnd, List.append_assoc]
    exact List.Perm.append (List.Perm.refl _) (ih _ (by omega))

theorem evenRowsPerm (h a x : Nat) (ha : a ≤ h+1) :
    (fromDiffs x (evenRows (h+1) a)).Perm (evenAll h a x ++ [evenEnd h a x]) := by
  induction a generalizing x with
  | zero => simp [evenRows, fromDiffs, evenAll, evenEnd]
  | succ a ih =>
    have r := evenRow h a x ha (evenRows (h+1) a)
    rw [show blocks (h+1) (h+1+(a+1)) (h+1+1) a ++ ([h+1+(a+1), (h+1+1)-(a+1), h+1+(a+1)] ++
        evenRows (h+1) a) = evenRows (h+1) (a+1) by simp [evenRows]] at r
    refine r.trans ?_
    simp only [evenAll, evenEnd, List.append_assoc]
    exact List.Perm.append (List.Perm.refl _) (ih _ (by omega))

end Golomb.AW
