import BadScience.Cube
import BadScience.Chamber
namespace BadScience
open Finset
noncomputable def cell (w : Fin 8 → ℝ) := univ.filter (fun x : Cube 8 => threshold < dot w x)

private lemma transfer (w : Fin 8 → ℝ) :
    (board.filter (hit w)).length = (cell w).card ∧
    ((board.filter (hit w)).map (fun p => score w p.v)).sum = ∑ x ∈ cell w, dot w x := by
  classical
  have count (l : List Vertex) (hl : ∀ p ∈ l, p ∈ board) :
      (l.filter (hit w)).length = (l.map (fun p => if threshold < dot w (bits p) then 1 else 0)).sum := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have he := score_bits w p (hl p (by simp))
      have ht := ih (fun q hq => hl q (by simp [hq]))
      by_cases h : threshold < dot w (bits p) <;> simp [hit,he,h,ht,Nat.add_comm]
  have total (l : List Vertex) (hl : ∀ p ∈ l, p ∈ board) :
      ((l.filter (hit w)).map (fun p => score w p.v)).sum =
        (l.map (fun p => if threshold < dot w (bits p) then dot w (bits p) else 0)).sum := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have he := score_bits w p (hl p (by simp))
      have ht := ih (fun q hq => hl q (by simp [hq]))
      by_cases h : threshold < dot w (bits p) <;> simp [hit,he,h,ht]
  constructor
  · rw [count board (fun _ h => h), sum_board (fun x => if threshold < dot w x then (1:ℕ) else 0)]
    simp only [cell,Finset.card_filter]
  · rw [total board (fun _ h => h), sum_board (fun x => if threshold < dot w x then dot w x else 0)]
    simp [cell,Finset.sum_filter]

theorem sorted_excess (w : Fin 8 → ℝ) (unit : ∑ i, w i ^ 2 = 1) (sorted : Monotone w)
    (pos : 0 ≤ w 0) : ∑ x : Cube 8, max 0 (dot w x - threshold) ≤ intercept := by
  have bd : ∑ x ∈ cell w, dot w x ≤ line (cell w).card := by
    by_cases cap : (cell w).card ≤ 47
    · obtain ⟨hc,hs⟩ := transfer w
      rw [← hs, ← hc]
      exact small_sorted w unit sorted pos (hc.trans_le cap)
    · have cs := Finset.sum_mul_sq_le_sq_mul_sq (cell w) (fun _ => (1:ℝ)) (dot w)
      simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
      have sq : ∑ x ∈ cell w, dot w x ^ 2 ≤ 128 := by
        rw [← half_moment w unit]
        calc
          _ = ∑ x ∈ cell w, (max 0 (dot w x))^2 := by
            apply Finset.sum_congr rfl; intro x hx
            rw [max_eq_right (threshold_pos.trans (Finset.mem_filter.mp hx).2).le]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
      have h := mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (cell w).card : (0:ℝ) ≤ _)
      have l := large_size (cell w).card (by omega)
      nlinarith [line_pos (cell w).card]
  have eqn : (∑ x : Cube 8, max 0 (dot w x-threshold)) =
      (∑ x ∈ cell w, dot w x) - (cell w).card * threshold := by
    rw [show ((cell w).card:ℝ)*threshold = ∑ _ ∈ cell w, threshold by simp]
    rw [← Finset.sum_sub_distrib,cell,Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    by_cases h : threshold < dot w x
    · simp [h,max_eq_right (sub_nonneg.mpr h.le)]
    · simp [h,max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
  rw [eqn]; unfold line at bd; linarith

noncomputable def reindex (w : Fin 8 → ℝ) (p : Equiv.Perm (Fin 8)) : Cube 8 ≃ Cube 8 where
  toFun x i := if w (p i) < 0 then !(x (p i)) else x (p i)
  invFun y j := if w j < 0 then !(y (p.symm j)) else y (p.symm j)
  left_inv x := by funext j; by_cases h : w j < 0 <;> simp [h]
  right_inv y := by funext i; by_cases h : w (p i) < 0 <;> simp [h]

theorem row_excess (w : Fin 8 → ℝ) (unit : ∑ i, w i ^ 2 = 1) :
    ∑ x : Cube 8, max 0 (dot w x - threshold) ≤ intercept := by
  let p := Tuple.sort (fun i => |w i|)
  let b := fun i => |w (p i)|
  have ub : ∑ i, b i ^ 2 = 1 := by
    simpa [b,sq_abs] using (Equiv.sum_comp p (fun i => w i ^ 2)).trans unit
  have hb := sorted_excess b ub (Tuple.monotone_sort (fun i : Fin 8 => |w i|)) (abs_nonneg (w (p 0)))
  let e := reindex w p
  have same (x : Cube 8) : dot b (e x) = dot w x := by
    rw [dot, dot, ← Equiv.sum_comp p (fun i => w i * (sgn (x i):ℝ))]
    apply Finset.sum_congr rfl; intro i _
    by_cases h : w (p i) < 0 <;> cases hx : x (p i) <;>
      simp [b,e,reindex,sgn,abs_of_neg,abs_of_nonneg,le_of_not_gt, *]
  have he := e.sum_comp (fun x => max 0 (dot b x-threshold))
  simp only [same] at he
  linarith

theorem abs_excess (w : Fin 8 → ℝ) (unit : ∑ i, w i ^ 2 = 1) :
    ∑ x : Cube 8, max 0 (|dot w x|-threshold) ≤ 2*intercept := by
  let g := fun x : Cube 8 => max 0 (dot w x-threshold)
  have pt (x : Cube 8) : max 0 (|dot w x|-threshold) = g x + g (flip 8 x) := by
    dsimp only [g]; rw [dot_flip]
    rcases le_total 0 (dot w x) with h|h
    · rw [abs_of_nonneg h,max_eq_left (show -dot w x-threshold ≤ 0 by linarith [threshold_pos]),add_zero]
    · rw [abs_of_nonpos h,max_eq_left (show dot w x-threshold ≤ 0 by linarith [threshold_pos]),zero_add]
  simp_rw [pt]; rw [Finset.sum_add_distrib,(flip 8).sum_comp g]
  have H : ∑ x, g x ≤ intercept := row_excess w unit
  linarith
end BadScience
