import Std

namespace Golomb.Rows

structure Row where
  lo : Nat
  hi : Nat
deriving DecidableEq

/-- Half-open intervals may touch at an endpoint, but do not overlap. -/
def Separated (a b : Row) : Prop := a.hi ≤ b.lo ∨ b.hi ≤ a.lo

def touches (a b : Row) : Bool :=
  decide (a.lo < b.hi ∧ b.lo < a.hi)

private def leftCharge (a b : Row) : Bool :=
  touches a b && decide (b.lo≤a.lo)

private def rightCharge (a b : Row) : Bool :=
  touches a b && decide (a.lo<b.lo)

def pairCount (xs ys : List Row) (p : Row → Row → Bool) : Nat :=
  (xs.map (fun x => ys.countP (p x))).sum

private theorem charge_split (a : Row) (ys : List Row) :
    ys.countP (touches a) =
      ys.countP (leftCharge a) + ys.countP (rightCharge a) := by
  induction ys with
  | nil => rfl
  | cons b ys ih =>
    by_cases h : b.lo≤a.lo
    · have k : ¬ a.lo<b.lo := by omega
      cases e : touches a b <;> simp [h,k,e,leftCharge,rightCharge] <;> omega
    · have k : a.lo<b.lo := by omega
      cases e : touches a b <;> simp [h,k,e,leftCharge,rightCharge] <;> omega

private theorem split_sum (xs ys : List Row) :
    pairCount xs ys touches = pairCount xs ys leftCharge + pairCount xs ys rightCharge := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq := charge_split x ys
    simp only [pairCount, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem swap_count (xs ys : List Row) (p : Row → Row → Bool) :
    pairCount xs ys p = pairCount ys xs (fun a b => p b a) := by
  have addcol (a : Row) (zs us : List Row) :
      pairCount zs (a::us) p =
        zs.countP (fun z => p z a) + pairCount zs us p := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      simp only [pairCount,List.map_cons,List.sum_cons,List.countP_cons] at ih ⊢
      omega
  induction ys with
  | nil =>
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simpa [pairCount] using ih
  | cons y ys ih =>
    rw [addcol y xs ys, ih]
    rfl

private theorem one_point (t : Nat) (ys : List Row)
    (disj : ys.Pairwise Separated) :
    ys.countP (fun b => decide (b.lo≤t ∧ t<b.hi)) ≤ 1 := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨here,rest⟩ := List.pairwise_cons.mp disj
    by_cases hit : y.lo≤t ∧ t<y.hi
    · have noMatch : ys.countP (fun b => decide (b.lo≤t ∧ t<b.hi)) =
          ys.countP (fun _ => false) := by
        apply List.countP_congr
        intro b hb
        have h : ¬ (b.lo≤t ∧ t<b.hi) := by
          intro both
          rcases here b hb with h|h <;> unfold Separated at * <;> omega
        simp [h]
      rw [List.countP_cons,noMatch]
      simp [hit]
    · simpa [List.countP_cons,hit] using ih rest

private theorem sum_one (xs ys : List Row) (p : Row → Row → Bool)
    (count : ∀ x∈xs, ys.countP (p x)≤1) :
    pairCount xs ys p≤xs.length := by
  induction xs with
  | nil => simp [pairCount]
  | cons x xs ih =>
    have h := count x (by simp)
    have r := ih (fun y hy => count y (by simp [hy]))
    simp only [pairCount,List.map_cons,List.sum_cons,List.length_cons] at r ⊢
    omega

/-- Two lists of pairwise disjoint half-open intervals have at most one
intersection per left endpoint when each intersection is charged to its later
left endpoint, with ties assigned to the first list. The two lists may
overlap each other and may include translates. -/
theorem overlappingRowPairs (xs ys : List Row)
    (aDisj : xs.Pairwise Separated) (bDisj : ys.Pairwise Separated) :
    pairCount xs ys touches ≤ xs.length+ys.length := by
  have left : pairCount xs ys leftCharge ≤ xs.length := by
    apply sum_one
    intro x _
    apply Nat.le_trans _ (one_point x.lo ys bDisj)
    apply List.countP_mono_left
    intro y _ h
    simp [leftCharge,touches] at h
    simp [h.1.1,h.2]
  have right : pairCount xs ys rightCharge ≤ ys.length := by
    rw [swap_count]
    apply sum_one
    intro y _
    apply Nat.le_trans _ (one_point y.lo xs aDisj)
    apply List.countP_mono_left
    intro x _ h
    simp [rightCharge,touches] at h
    have le : x.lo≤y.lo := by omega
    simp [le,h.1.2]
  rw [split_sum]
  omega

def translate (d : Nat) (r : Row) : Row := ⟨r.lo+d,r.hi+d⟩

theorem translatedOverlap (xs : List Row) (d H : Nat)
    (ordered : xs.Pairwise Separated) (rows : xs.length≤H) :
    pairCount (xs.map (translate d)) xs touches≤2*H := by
  have shift : (xs.map (translate d)).Pairwise Separated := by
    rw [List.pairwise_map]
    apply ordered.imp
    intro a b h
    simpa [Separated,translate] using h
  have bound := overlappingRowPairs _ _ shift ordered
  simp at bound
  omega

#print axioms overlappingRowPairs
#print axioms translatedOverlap


private theorem boundedRows (xs : List Row) (p : Row → Bool) (w : Row → Nat) (cap : Nat)
    (yes : ∀ x ∈ xs, p x = true → w x ≤ cap)
    (no : ∀ x ∈ xs, p x = false → w x = 0) :
    (xs.map w).sum ≤ xs.countP p * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have r := ih (fun x hx => yes x (by simp [hx])) (fun x hx => no x (by simp [hx]))
    cases e : p x with
    | false =>
      have h := no x (by simp) e
      simp [e,h,r]
    | true =>
      have h := yes x (by simp) e
      simp only [List.map_cons,List.sum_cons,List.countP_cons,e,ite_true,Nat.add_mul]
      omega

/-- Sixteen progression pairs with at most two matches each give the long-band
64H bound for cross-row pairs. The hypotheses are the interval support and
per-overlap count from the progression geometry. -/
theorem crossRowBudget (xs : List Row) (d H : Nat) (hits : Row → Row → Nat)
    (ordered : xs.Pairwise Separated) (rows : xs.length≤H)
    (inside : ∀ a b, touches a b = true → hits a b≤32)
    (outside : ∀ a b, touches a b = false → hits a b=0) :
    (((xs.map (translate d)).map (fun a => (xs.map (hits a)).sum)).sum)≤64*H := by
  let shifted := xs.map (translate d)
  have pointwise (a : Row) :
      (xs.map (hits a)).sum≤xs.countP (touches a)*32 :=
    boundedRows xs (touches a) (hits a) 32
      (fun b _ => inside a b) (fun b _ => outside a b)
  have total (ys : List Row) :
      (ys.map (fun a => (xs.map (hits a)).sum)).sum≤pairCount ys xs touches*32 := by
    induction ys with
    | nil => simp [pairCount]
    | cons a ys ih =>
      have h := pointwise a
      simp only [pairCount,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
      omega
  have first := total shifted
  have second := Nat.mul_le_mul_right 32 (translatedOverlap xs d H ordered rows)
  have eq : (2*H)*32=64*H := by omega
  exact Nat.le_trans first (eq ▸ second)

#print axioms crossRowBudget
end Golomb.Rows
