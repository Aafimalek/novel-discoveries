import Order17CaseConditions
import Order17Discrepancy

open Finset
open scoped BigOperators

namespace DegreeFiveOClique

/-- Sum over each unordered pair once, in the order of the SAT generator. -/
def pairSum {n} (S : Finset (Fin n)) (f : Fin n → Fin n → ℤ) :=
  ∑ x ∈ S, ∑ y ∈ S, if x < y then f x y else 0

private theorem split_ordered {n} (S : Finset (Fin n)) (f : Fin n → Fin n → ℤ)
    (hz : ∀ x, f x x = 0) :
    (∑ x ∈ S, ∑ y ∈ S, f x y) = pairSum S f + pairSum S (fun x y => f y x) := by
  have hp (x y : Fin n) : f x y = (if x < y then f x y else 0) +
      (if y < x then f x y else 0) := by
    rcases lt_trichotomy x y with h | rfl | h <;> simp_all [not_lt_of_gt]
  have he : (∑ x ∈ S, ∑ y ∈ S, f x y) =
      ∑ x ∈ S, ∑ y ∈ S, ((if x < y then f x y else 0) + (if y < x then f x y else 0)) :=
    sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => hp x y))
  simp only [sum_add_distrib] at he
  rw [he, pairSum, pairSum, sum_comm (f := fun x y => if y < x then f x y else 0)]

def repeatCap (B : Fin 17 → Fin 17 → Bool) (s : Nat) : ℤ :=
  6 - (outD B 0 - 2)^2 -
    2 * (((univ.erase 0).filter (fun x => outD B x = 1 ∨ outD B x = 4)).card : ℤ) -
    ((∑ i, continuationDegree B s i) - 12)

/-- The exact number of nonanchor repeated routes is the residual `cap`
in the strengthened SAT formulas. -/
theorem order17_repeatCount (B : Fin 17 → Fin 17 → Bool) (h : Oclique B) {s : Nat}
    (hs : s ≤ 4)
    (hp : ∀ x, B 0 x = decide (0 < x.val ∧ x.val ≤ s))
    (hq : ∀ x, B x 0 = decide (s < x.val ∧ x.val ≤ 4))
    (hz : outD B 0 + inD B 0 = 4) (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    pairSum (univ.erase 0) (routeSurplus B) = repeatCap B s := by
  let S : Finset (Fin 17) := univ.erase 0
  have he := split_ordered S (routeSurplus B) (routeSurplus_self B h)
  have sym : (fun x y => routeSurplus B y x) = routeSurplus B := by
    funext x y
    exact routeSurplus_symm B y x
  rw [sym] at he
  have hpair := routeSurplus_erase_anchor B h 0
  have hc := order17_routeSurplus B (by simp) hz hd
  rw [order17_splitLossTotal B h (by simp) hz hd] at hc
  have hrow : (∑ y, routeSurplus B 0 y) = (∑ i, continuationDegree B s i) - 12 := by
    rw [← continuationDegree_sum B hs hp hq]
    simp [routeSurplus, sum_sub_distrib, sum_route, sum_req, hz]
    ring
  change (∑ x ∈ S, ∑ y ∈ S, routeSurplus B x y) = _ at hpair
  change pairSum S _ = _
  unfold repeatCap
  omega

/-- The cap bounds the multiplicity of every individual nonanchor pair. -/
theorem routeSurplus_le_pairSum (B : Fin 17 → Fin 17 → Bool) (h : Oclique B)
    (S : Finset (Fin 17)) {u v} (hu : u ∈ S) (hv : v ∈ S) (hlt : u < v) :
    routeSurplus B u v ≤ pairSum S (routeSurplus B) := by
  let f (x y : Fin 17) : ℤ := if x < y then routeSurplus B x y else 0
  have hn (x y) : 0 ≤ f x y := by unfold f; split <;> simp [routeSurplus_nonneg B h]
  have he := (single_le_sum (fun y (_ : y ∈ S) => hn u y) hv).trans
    (single_le_sum (fun x (_ : x ∈ S) => sum_nonneg (fun y (_ : y ∈ S) => hn x y)) hu)
  simpa only [f, if_pos hlt, pairSum] using he

/-- The sum of the two endpoint discrepancies is the weight of each
unordered repeat in the weighted branch enumeration. -/
theorem order17_repeatWeight (B : Fin 17 → Fin 17 → Bool) (h : Oclique B)
    (hz : outD B 0 + inD B 0 = 4) (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    2 * pairSum univ (fun x y => (discrepancy B x + discrepancy B y) * routeSurplus B x y) =
      -7 * discrepancy B 0 - ∑ x, discrepancy B x * (a B x 0 + a B 0 x) := by
  have hh := order17_discrepancyIdentity B (by simp) hz hd
  rw [← hh]
  congr 1
  simp_rw [mul_sum]
  rw [split_ordered univ (fun x y => discrepancy B x * routeSurplus B x y)
    (by intro x; simp [routeSurplus_self B h])]
  unfold pairSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases he : x < y <;> simp [he, add_mul, routeSurplus_symm B y x]

#print axioms order17_repeatCount
#print axioms order17_repeatWeight

end DegreeFiveOClique
