import Order17Sort

open Finset
open scoped BigOperators

namespace DegreeFiveOClique

/-- Semidegrees in the four directions that continue a route from the anchor. -/
def continuationDegree (B : Fin 17 → Fin 17 → Bool) (side : Nat) (bit : Fin 4) : ℤ :=
  let x := anchorNeighbor bit
  if x.val ≤ side then outD B x else inD B x

theorem continuationDegree_bounds (B : Fin 17 → Fin 17 → Bool) (h : Oclique B)
    (hd : ∀ x, outD B x + inD B x ≤ 5) (side : Nat) (i : Fin 4) :
    1 ≤ continuationDegree B side i ∧ continuationDegree B side i ≤ 4 := by
  let x := anchorNeighbor i
  have hi := order17_positive_in B h (by simp) hd x
  have ho := order17_positive_out B h (by simp) hd x
  have hj := hd x
  change 1 ≤ (if x.val ≤ side then outD B x else inD B x) ∧
    (if x.val ≤ side then outD B x else inD B x) ≤ 4
  by_cases hx : x.val ≤ side <;> simp only [hx, if_true, if_false] <;> omega

private def anchorEmbedding : Fin 4 ↪ Fin 17 where
  toFun := anchorNeighbor
  inj' := by
    intro x y h
    have he := congrArg Fin.val h
    change x.val + 1 = y.val + 1 at he
    exact Fin.ext (by omega)

theorem continuationDegree_sum (B : Fin 17 → Fin 17 → Bool) {side : Nat}
    (hs : side ≤ 4)
    (hp : ∀ x, B 0 x = decide (0 < x.val ∧ x.val ≤ side))
    (hq : ∀ x, B x 0 = decide (side < x.val ∧ x.val ≤ 4)) :
    (∑ x, (a B 0 x * outD B x + a B x 0 * inD B x)) =
      ∑ bit, continuationDegree B side bit := by
  let neighbors := univ.map anchorEmbedding
  let term (x : Fin 17) := a B 0 x * outD B x + a B x 0 * inD B x
  have hn (x : Fin 17) : x ∈ neighbors ↔ 0 < x.val ∧ x.val ≤ 4 := by
    change x ∈ univ.map anchorEmbedding ↔ _
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i,rfl⟩
      change 0 < i.val + 1 ∧ i.val + 1 ≤ 4
      omega
    · intro hx
      refine ⟨⟨x.val - 1, by omega⟩, Fin.ext ?_⟩
      change x.val - 1 + 1 = x.val
      omega
  have hoff (x : Fin 17) (hx : x ∉ neighbors) : term x = 0 := by
    have he := mt (hn x).mpr hx
    have hout : ¬ (0 < x.val ∧ x.val ≤ side) := by omega
    have hin : ¬ (side < x.val ∧ x.val ≤ 4) := by omega
    have hpo : B 0 x = false := by simp only [hp, hout, decide_false]
    have hqi : B x 0 = false := by simp only [hq, hin, decide_false]
    simp [term, a, hpo, hqi]
  change (∑ x, term x) = _
  rw [← sum_subset (subset_univ neighbors) (fun x _ => hoff x)]
  unfold neighbors
  rw [sum_map]
  apply sum_congr rfl
  intro bit _
  let x := anchorNeighbor bit
  have h0 : 0 < x.val := by change 0 < bit.val + 1; omega
  have h4 : x.val ≤ 4 := by change bit.val + 1 ≤ 4; omega
  have hne : x ≠ 0 := by intro he; simp [he] at h0
  change term x = if x.val ≤ side then outD B x else inD B x
  by_cases hl : x.val ≤ side
  · simp [term, a, hp, hq, h0, hne, hl, Nat.not_lt.mpr hl]
  · simp [term, a, hp, hq, hl, Nat.lt_of_not_ge hl, h4]

/-- The four continuation counts obey the anchor census budget. Here the
budget counts the imbalance losses at all degree-five vertices. -/
theorem continuationDegree_budget (B : Fin 17 → Fin 17 → Bool) (h : Oclique B) {side : Nat}
    (hs : side ≤ 4)
    (hp : ∀ x, B 0 x = decide (0 < x.val ∧ x.val ≤ side))
    (hq : ∀ x, B x 0 = decide (side < x.val ∧ x.val ≤ 4))
    (hz : outD B 0 + inD B 0 = 4)
    (hd : ∀ x, x ≠ 0 → outD B x + inD B x = 5) :
    let D := ∑ i, continuationDegree B side i
    let U := (univ.erase 0).filter (fun x => outD B x = 1 ∨ outD B x = 4)
    12 ≤ D ∧ D ≤ 18 - (outD B 0 - 2)^2 - 2 * (U.card : ℤ) := by
  have hb := order17_continuationBudget B h (by simp) hz hd
  dsimp only at hb ⊢
  rw [← continuationDegree_sum B hs hp hq]
  exact hb

#print axioms continuationDegree_budget
#print axioms continuationDegree_bounds

end DegreeFiveOClique
