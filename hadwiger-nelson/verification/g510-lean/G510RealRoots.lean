import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

namespace PlaneColouring

/-- Completeness of the real order gives the roots needed by the coordinate tower. -/
theorem exists_real_mul_self (r : ℝ) (hr : 0 ≤ r) : ∃ s : ℝ, s * s = r := by
  let S : Set ℝ := {x | 0 ≤ x ∧ x * x ≤ r}
  have hzero : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using hr⟩
  have hbounded : BddAbove S := by
    refine ⟨r + 1, ?_⟩
    intro x hx
    change 0 ≤ x ∧ x * x ≤ r at hx
    by_contra! hlt
    have hx1 : 1 < x := by linarith
    have hprod := mul_pos (lt_trans zero_lt_one hx1) (sub_pos.mpr hx1)
    nlinarith [hx.2]
  obtain ⟨s, hs⟩ := Real.exists_isLUB ⟨0, hzero⟩ hbounded
  have hs0 : 0 ≤ s := hs.1 hzero
  refine ⟨s, ?_⟩
  rcases lt_trichotomy (s * s) r with hlt | heq | hgt
  · exfalso
    let e := min 1 ((r - s * s) / (2 * s + 1))
    have hden : 0 < 2 * s + 1 := by linarith
    have he : 0 < e := lt_min zero_lt_one (div_pos (sub_pos.mpr hlt) hden)
    have he1 : e ≤ 1 := min_le_left _ _
    have heprod : e * (2 * s + 1) ≤ r - s * s :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    have hesq : e * e ≤ e := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he1)]
    have hstep : s + e ∈ S := ⟨add_nonneg hs0 he.le, by nlinarith⟩
    exact (not_lt_of_ge (hs.1 hstep)) (lt_add_of_pos_right s he)
  · exact heq
  · exfalso
    have hspos : 0 < s := by
      apply lt_of_le_of_ne hs0
      intro hz
      rw [← hz, zero_mul] at hgt
      exact (not_lt_of_ge hr) hgt
    let e := min s ((s * s - r) / (2 * s))
    have hden : 0 < 2 * s := by linarith
    have he : 0 < e := lt_min hspos (div_pos (sub_pos.mpr hgt) hden)
    have hes : e ≤ s := min_le_left _ _
    have heprod : e * (2 * s) ≤ s * s - r :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    have hsquare : r ≤ (s - e) * (s - e) := by nlinarith [sq_nonneg e]
    have hub : s - e ∈ upperBounds S := by
      intro x hx
      change 0 ≤ x ∧ x * x ≤ r at hx
      by_contra! hlt
      have hsum : 0 < x + (s - e) := by linarith
      nlinarith [mul_pos (sub_pos.mpr hlt) hsum, hx.2]
    exact (not_lt_of_ge (hs.2 hub)) (sub_lt_self _ he)

noncomputable def lightweightSqrt (r : ℝ) : ℝ :=
  if hr : 0 ≤ r then Classical.choose (exists_real_mul_self r hr) else 0

theorem sq_lightweightSqrt {r : ℝ} (hr : 0 ≤ r) : lightweightSqrt r ^ 2 = r := by
  rw [lightweightSqrt, dite_eq_left hr, pow_two]
  exact Classical.choose_spec (exists_real_mul_self r hr)

#print axioms exists_real_mul_self
#print axioms sq_lightweightSqrt

end PlaneColouring
