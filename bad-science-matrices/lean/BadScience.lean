import BadScience.Witness
import BadScience.Matrix
namespace BadScience
/-- Exact maximum of the uniform-sign matrix functional, including attainment. -/
theorem exact_optimum {d k : ℕ} [NeZero k] (hd₀ : 4 ≤ d) (hd₁ : d ≤ 8)
    (hk₀ : 4 ≤ k) (hk₁ : k ≤ 8) :
    IsGreatest {v : ℝ | ∃ A : Fin k → Fin d → ℝ, UnitRows A ∧ beta A = v} (opt k) := by
  obtain ⟨A,hu,hl⟩ := attained hk₀ hk₁ hd₀
  exact ⟨⟨A,hu,le_antisymm (upper hd₁ A hu) hl⟩,fun _ ⟨M,hm,he⟩ => he ▸ upper hd₁ M hm⟩
#print axioms exact_optimum
end BadScience
