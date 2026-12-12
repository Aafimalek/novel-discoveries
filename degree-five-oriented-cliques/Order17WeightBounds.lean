import Order17Histogram

open Finset

namespace DegreeFiveOClique.Census

def weightTarget (s : Nat) (row : CaseRow) : ℤ :=
  -7 * anchorDelta s - ∑ i, nearDelta s row i

def twiceBudget (s : Nat) (b : ℤ) : ℤ :=
  12 - 2 * ((s : ℤ) - 2)^2 - 4 * b

def sharpUpper (s : Nat) (row : CaseRow) (t : ℤ) : Prop :=
  t = 0 ∧ ∀ i : Fin 4, i ≠ 0 → nearDelta s row i ≤ 1

instance (s row t) : Decidable (sharpUpper s row t) := by
  unfold sharpUpper
  infer_instance

theorem adjacent_sum {B s row sorted} (hs : s = 1 ∨ s = 2) (p : PinnedRow B s row sorted)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    (∑ x, discrepancy B x * (a B x 0 + a B 0 x)) = ∑ i, nearDelta s row i := by
  have near (i : Fin 4) : a B (anchorNeighbor i) 0 + a B 0 (anchorNeighbor i) = 1 := by
    simp only [a,p.anchorOut,p.anchorIn]
    rcases hs with rfl | rfl <;> fin_cases i <;> decide
  have far (j : Fin 12) : a B (outsideLabel j) 0 + a B 0 (outsideLabel j) = 0 := by
    have h : 4 < (outsideLabel j).val := by change 4 < j.val+5; omega
    have h' : s < (outsideLabel j).val := by omega
    simp [a,p.anchorOut,p.anchorIn,not_le.mpr h,not_le.mpr h']
  have zero : a B 0 0 = 0 := by simp [a,p.anchorOut]
  rw [sum_anchor_blocks]
  simp only [zero,near,far,p.delta hd,mul_one,add_zero,mul_zero,sum_const_zero,zero_add]

private theorem ordered_weight {B s row sorted} (hs : s = 1 ∨ s = 2) (p : PinnedRow B s row sorted)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    (∑ x, ∑ y, (discrepancy B x + discrepancy B y) * routeSurplus B x y) =
      weightTarget s row := by
  obtain ⟨ho,hi⟩ := p.anchor_degrees hs
  have hh := order17_discrepancyIdentity B (by simp) (z := 0) (by omega) hd
  rw [adjacent_sum hs p hd,p.anchor_delta hs] at hh
  unfold weightTarget
  rw [←hh,two_mul]
  simp only [add_mul,sum_add_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [routeSurplus_symm B y x]

private theorem delta_bound {B s row sorted} (h : Oclique B) (hs : s = 1 ∨ s = 2)
    (p : PinnedRow B s row sorted) (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) (x) :
    -3 ≤ discrepancy B x ∧ discrepancy B x ≤ 3 ∧
    (sharpUpper s row (hist B 4) → x ≠ 1 → discrepancy B x ≤ 1) := by
  have ho := order17_positive_out B h (by simp) (p.maxDegree hs hd) x
  have hi := order17_positive_in B h (by simp) (p.maxDegree hs hd) x
  have hm := p.maxDegree hs hd x
  refine ⟨by unfold discrepancy; omega, by unfold discrepancy; omega, ?_⟩
  intro sharp hx
  by_cases hz : x = 0
  · subst x
    rw [p.anchor_delta hs]
    unfold anchorDelta
    omega
  by_cases hn : x.val ≤ 4
  · let i : Fin 4 := ⟨x.val - 1,by omega⟩
    have he : x = anchorNeighbor i := Fin.ext (by change x.val = x.val-1+1; omega)
    rw [he,p.delta hd]
    exact sharp.2 i (by intro e; apply hx; rw [he,e]; rfl)
  · let j : Fin 12 := ⟨x.val - 5,by omega⟩
    have he : outsideLabel j = x := Fin.ext (by change x.val-5+5 = x.val; omega)
    have hc : outD B x ≠ 4 := by
      intro hh
      have hle : (if outD B (outsideLabel j) = 4 then (1 : ℤ) else 0) ≤ hist B 4 := by
        refine single_le_sum (f := fun i => if outD B (outsideLabel i) = 4 then (1 : ℤ) else 0) ?_ (mem_univ j)
        intro i _
        dsimp only
        split <;> decide
      rw [he,hh,if_pos rfl,sharp.1] at hle
      omega
    have := hd x hz
    unfold discrepancy
    omega

/-- Each ordered repeat contributes a weight in [-6,6]. When only vertex
one can have discrepancy three, distinct endpoints give an upper bound of four. -/
theorem weight_bounds {B s row sorted} (h : Oclique B) (hs : s = 1 ∨ s = 2)
    (p : PinnedRow B s row sorted) (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    let n := twiceBudget s (rowFlags row + exteriorFlags B)
    (-6) * n ≤ weightTarget s row ∧
      weightTarget s row ≤ (if sharpUpper s row (hist B 4) then 4 else 6) * n := by
  obtain ⟨ho,hi⟩ := p.anchor_degrees hs
  have hz : outD B 0 + inD B 0 = 4 := by omega
  have ht := order17_routeSurplus B (by simp) hz hd
  rw [order17_splitLossTotal B h (by simp) hz hd,ho,row_flags_exact p hd] at ht
  have eq : twiceBudget s (rowFlags row + exteriorFlags B) =
      ∑ x, ∑ y, routeSurplus B x y := by rw [ht]; unfold twiceBudget; ring
  dsimp only
  rw [eq,←ordered_weight hs p hd]
  simp only [mul_sum]
  constructor
  · refine sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_
      (routeSurplus_nonneg B h x y)
    have := (delta_bound h hs p hd x).1
    have := (delta_bound h hs p hd y).1
    omega
  · refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases he : x = y
    · simp [he,routeSurplus_self B h]
    apply mul_le_mul_of_nonneg_right _ (routeSurplus_nonneg B h x y)
    obtain ⟨_,hx,ax⟩ := delta_bound h hs p hd x
    obtain ⟨_,hy,ay⟩ := delta_bound h hs p hd y
    split
    · next ht =>
        by_cases e : x = 1
        · have := ay ht (by omega); omega
        · have := ax ht e; omega
    · omega

#print axioms weight_bounds

end DegreeFiveOClique.Census
