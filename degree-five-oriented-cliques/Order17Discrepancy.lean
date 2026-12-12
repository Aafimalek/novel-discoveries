import Order17Budget

open Finset
open scoped BigOperators

namespace DegreeFiveOClique

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (A : V → V → Bool)

/-- Signed discrepancy between outgoing and incoming arcs. -/
def discrepancy (x : V) : ℤ := outD A x - inD A x

private lemma sum_discrepancy : (∑ x, discrepancy A x) = 0 := by
  unfold discrepancy outD inD
  rw [sum_sub_distrib, sub_eq_zero]
  exact sum_comm

private lemma sum_swap_right (f g : V → V → ℤ) :
    (∑ x, ∑ y, (f x y + g x y)) = ∑ x, ∑ y, (f x y + g y x) := by
  simp only [sum_add_distrib]
  rw [sum_comm (f := g)]

/-- Weighted route excess for the order-17 degree profile.
Symmetry of the route surplus gives each unordered pair the sum of
its endpoint discrepancies. The right side uses only the anchor and
the discrepancies of its four neighbors. -/
theorem order17_discrepancyIdentity (hn : Fintype.card V = 17) {z : V}
    (hz : outD A z + inD A z = 4)
    (hdeg : ∀ x, x ≠ z → outD A x + inD A x = 5) :
    2 * (∑ x, discrepancy A x * (∑ y, routeSurplus A x y)) =
      -7 * discrepancy A z -
        ∑ x, discrepancy A x * (a A x z + a A z x) := by
  classical
  let deg (x : V) := outD A x + inD A x
  let δ := discrepancy A
  let direct := ∑ x, δ x * deg x
  let through := ∑ x, ∑ y, a A x y * (δ x * outD A y + δ y * inD A x)
  let near := ∑ x, δ x * (a A x z + a A z x)
  have hdegree (x : V) : deg x = 5 - if x = z then 1 else 0 := by
    by_cases hx : x = z
    · subst x
      simpa using hz
    · simpa [deg, hx] using hdeg x hx
  have hδ : (∑ x, δ x) = 0 := sum_discrepancy A
  have hDirect : direct = - δ z := by
    simp [direct, hdegree, mul_sub, mul_ite, sum_sub_distrib, ← sum_mul, hδ]
  have hRows (x : V) : (∑ y, routeSurplus A x y) =
      deg x + (∑ y, (a A x y * outD A y + a A y x * inD A y)) - 16 := by
    simp [routeSurplus, sum_sub_distrib, sum_route, sum_req, hn, deg]
  have hweighted : (∑ x, δ x * (∑ y, routeSurplus A x y)) = direct + through := by
    simp only [hRows, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, hδ,
      zero_mul, sub_zero, direct, through, mul_sum]
    rw [sum_comm (f := fun x y => δ x * (a A y x * inD A y))]
    apply congrArg ((∑ x, δ x * deg x) + ·)
    congr 1 <;> (apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; ring)
  have hNeighborDeg (x : V) :
      (∑ y, (a A x y + a A y x) * deg y) = 5 * deg x - (a A x z + a A z x) := by
    change _ = 5 * ((∑ y, a A x y) + ∑ y, a A y x) - _
    simp only [hdegree, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_mul,
      sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    ring
  have hThrough : 2 * through = 5 * direct - near := by
    calc
      2 * through = ∑ x, ∑ y, a A x y * (δ x * deg y + δ y * deg x) := by
        change 2 * (∑ x, ∑ y, a A x y * (δ x * outD A y + δ y * inD A x)) = _
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        dsimp [δ, discrepancy, deg]
        ring
      _ = ∑ x, δ x * (∑ y, (a A x y + a A y x) * deg y) := by
        simp only [mul_add]
        rw [sum_swap_right (fun x y => a A x y * (δ x * deg y))
          (fun x y => a A x y * (δ y * deg x))]
        simp only [mul_sum]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        ring
      _ = _ := by
        simp only [hNeighborDeg, mul_sub, sum_sub_distrib, mul_left_comm (δ _) 5,
          ← mul_sum, direct, near]
  change 2 * (∑ x, δ x * (∑ y, routeSurplus A x y)) = -7 * δ z - near
  rw [hweighted, mul_add, hThrough, hDirect]
  ring

#print axioms order17_discrepancyIdentity

end DegreeFiveOClique
