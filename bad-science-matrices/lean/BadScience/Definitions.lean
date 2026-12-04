import BadScience.Cube
namespace BadScience
open Finset
noncomputable def peak {d k : ℕ} [NeZero k] (A : Fin k → Fin d → ℝ) (x : Cube d) : ℝ :=
  univ.sup' univ_nonempty (fun i => |dot (A i) x|)
noncomputable def beta {d k : ℕ} [NeZero k] (A : Fin k → Fin d → ℝ) : ℝ :=
  (∑ x : Cube d, peak A x) / 2^d
def UnitRows {d k : ℕ} (A : Fin k → Fin d → ℝ) := ∀ i, ∑ j, A i j ^ 2 = 1
noncomputable def opt (k : ℕ) : ℝ := ((8-(k:ℝ))*Real.sqrt 3+2*((k:ℝ)-4))/4

end BadScience
