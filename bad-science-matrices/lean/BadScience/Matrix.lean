import BadScience.OneRow
import BadScience.MatrixDefs
namespace BadScience
open Finset
theorem upper_eight {k : ℕ} [NeZero k] (A : Fin k → Fin 8 → ℝ) (hu : UnitRows A) :
    beta A ≤ opt k := by
  let g := fun i x => max 0 (|dot (A i) x|-threshold)
  have pt (x : Cube 8) : peak A x ≤ threshold + ∑ i, g i x := by
    apply Finset.sup'_le
    intro i _
    have h := Finset.single_le_sum (f := fun j => g j x) (fun j _ => le_max_left _ _) (Finset.mem_univ i)
    have h' : |dot (A i) x|-threshold ≤ g i x := le_max_right _ _
    linarith
  have n : Fintype.card (Cube 8) = 256 := by simp [Cube,Fintype.card_pi]
  have h := Finset.sum_le_sum (s := univ) (fun x _ => pt x)
  rw [Finset.sum_add_distrib,Finset.sum_comm (f := fun x i => g i x)] at h
  have hs := Finset.sum_le_sum (s := univ) (fun i _ => abs_excess (A i) (hu i))
  change (∑ i, ∑ x, g i x) ≤ ∑ _ : Fin k, 2*intercept at hs
  simp [n] at h hs
  unfold beta opt; norm_num
  unfold threshold intercept at *
  linarith

theorem upper {d k : ℕ} [NeZero k] (hd : d ≤ 8) (A : Fin k → Fin d → ℝ) (hu : UnitRows A) :
    beta A ≤ opt k := by
  induction hd using Nat.decreasingInduction with
  | self => exact upper_eight A hu
  | of_succ d hd ih =>
    rw [← beta_pad A]
    exact ih (pad A) (pad_unit A hu)
end BadScience
