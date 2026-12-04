import BadScience.Definitions
namespace BadScience
open Finset
noncomputable def pad {d k : ℕ} (A : Fin k → Fin d → ℝ) (i : Fin k) : Fin (d+1) → ℝ :=
  Fin.cons 0 (A i)

theorem pad_unit {d k : ℕ} (A : Fin k → Fin d → ℝ) (hu : UnitRows A) : UnitRows (pad A) := by
  intro i
  simpa [pad,Fin.sum_univ_succ] using hu i

theorem beta_pad {d k : ℕ} [NeZero k] (A : Fin k → Fin d → ℝ) : beta (pad A) = beta A := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) => Bool)
  have pt (y : Bool × Cube d) : peak (pad A) (e y) = peak A y.2 := by
    have row (i : Fin k) : dot (pad A i) (e y) = dot (A i) y.2 := by
      simp [dot,pad,e,Fin.consEquiv_apply,Fin.sum_univ_succ]
    simp only [peak,row]
  unfold beta
  rw [← e.sum_comp (peak (pad A))]
  simp_rw [pt]
  rw [Fintype.sum_prod_type]
  simp [pow_succ]
  ring

end BadScience
