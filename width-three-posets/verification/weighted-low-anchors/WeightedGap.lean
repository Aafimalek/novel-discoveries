import WeightedAntitone

namespace WidthThree.WeightedLowAnchors

open WidthThree.JointPool

/-- The total size before a fixed label, counted over all order fibers. -/
def fiberCount {Order : Type} (orders : List Order) (bins : Order → List Nat)
    (rank : Order → Nat) : Nat :=
  (orders.map fun o => prefixCount (rank o) (bins o)).sum

/-- Sum a common weighted comparison over all fibers. -/
theorem fiberCount_le {Order : Type} (orders : List Order) (bins : Order → List Nat)
    (x y r s : Order → Nat) (a b p q m n : Nat)
    (pointwise : ∀ o ∈ orders, m * (p * prefixCount (x o) (bins o) + q * prefixCount (y o) (bins o))
      ≤ n * (a * prefixCount (r o) (bins o) + b * prefixCount (s o) (bins o))) :
    m * (p * fiberCount orders bins x + q * fiberCount orders bins y)
      ≤ n * (a * fiberCount orders bins r + b * fiberCount orders bins s) := by
  induction orders with
  | nil => simp [fiberCount]
  | cons o os ih =>
    have one := pointwise o (List.mem_cons_self ..)
    have rest := ih fun v hv => pointwise v (List.mem_cons_of_mem _ hv)
    have expand (k w z l₁ l₂ r₁ r₂ : Nat) :
        k * (w * (l₁ + r₁) + z * (l₂ + r₂))
          = k * (w * l₁ + z * l₂) + k * (w * r₁ + z * r₂) := by
      simp only [Nat.mul_add]
      ac_rfl
    simpa only [fiberCount, List.map_cons, List.sum_cons, expand] using Nat.add_le_add one rest

private theorem weighted_strict (p q x y r s : Nat) (h : 0 < p + q)
    (left : x < r) (right : y < s) : p * x + q * y < p * r + q * s := by
  by_cases hp : 0 < p
  · exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left left hp)
      (Nat.mul_le_mul_left q (Nat.le_of_lt right))
  · have hq : 0 < q := by omega
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left p (Nat.le_of_lt left))
      (Nat.mul_lt_mul_of_pos_left right hq)

/-- If both head proportions exceed two thirds and both anchor proportions
are below one third, their denominator-cleared weighted counts cannot satisfy
the rank comparison. -/
theorem weighted_gap_impossible (a b p q t x y r s : Nat)
    (anchors : 0 < a + b) (heads : 0 < p + q)
    (hx : 2 * t < 3 * x) (hy : 2 * t < 3 * y) (hr : 3 * r < t) (hs : 3 * s < t)
    (counts : (a + b) * (p * x + q * y) ≤ 2 * (p + q) * (a * r + b * s)) : False := by
  have upper := Nat.mul_lt_mul_of_pos_left (weighted_strict a b _ _ _ _ anchors hr hs)
    (show 0 < 2 * (p + q) from Nat.mul_pos (by decide) heads)
  have lower := Nat.mul_lt_mul_of_pos_left (weighted_strict p q _ _ _ _ heads hx hy) anchors
  have bound := Nat.mul_le_mul_left 3 counts
  have head_factor (p q k x y : Nat) :
      p * (k * x) + q * (k * y) = k * (p * x + q * y) := by
    rw [Nat.mul_add, Nat.mul_left_comm k p, Nat.mul_left_comm k q]
  have head_total (p q t : Nat) : p * t + q * t = (p + q) * t := (Nat.add_mul ..).symm
  rw [head_total, head_factor, Nat.mul_left_comm (a + b) 3] at lower
  rw [head_factor, head_total] at upper
  have e₁ : 2 * (p + q) * (3 * (a * r + b * s)) = 3 * (2 * (p + q) * (a * r + b * s)) := by ac_rfl
  have e₂ : 2 * (p + q) * ((a + b) * t) = (a + b) * ((p + q) * (2 * t)) := by ac_rfl
  rw [e₁, e₂] at upper
  exact Nat.lt_asymm lower (Nat.lt_of_le_of_lt bound upper)

/-- The two-low/two-high gap is impossible when each fiber has antitone cut
counts and the rank hypotheses hold with the same four weights. -/
theorem weighted_fiber_gap_impossible {Order : Type} (orders : List Order)
    (bins : Order → List Nat) (x y r s : Order → Nat) (u alpha beta p q : Nat)
    (hu : 0 < u) (ha : alpha ≤ u) (hb : beta ≤ u)
    (anchors : 0 < alpha + beta) (heads : 0 < p + q)
    (antitone : ∀ o ∈ orders, binsAntitone (bins o))
    (order : ∀ o ∈ orders, (u - alpha ≤ r o ∧ u ≤ s o) ∨ (u ≤ r o ∧ u - beta ≤ s o))
    (head : ∀ o ∈ orders, (alpha + beta) * (p * x o + q * y o) + 2 * (p + q) * (alpha * beta)
      ≤ 2 * (p + q) * ((alpha + beta) * u)) :
    let t := (orders.map fun o => (bins o).sum).sum
    ¬ (2 * t < 3 * fiberCount orders bins x ∧ 2 * t < 3 * fiberCount orders bins y ∧
       3 * fiberCount orders bins r < t ∧ 3 * fiberCount orders bins s < t) := by
  intro t h
  have counts := fiberCount_le orders bins x y r s beta alpha p q
    (alpha + beta) (2 * (p + q)) fun o ho =>
      weighted_anchor_prefix_counts u alpha beta p q (x o) (y o) (r o) (s o) hu ha hb
        (order o ho) (head o ho) (bins o) (antitone o ho)
  exact weighted_gap_impossible beta alpha p q t _ _ _ _
    (by simpa only [Nat.add_comm beta alpha] using anchors)
    heads h.1 h.2.1 h.2.2.1 h.2.2.2 (by simpa only [Nat.add_comm beta alpha] using counts)

#print axioms fiberCount_le
#print axioms weighted_gap_impossible
#print axioms weighted_fiber_gap_impossible

end WidthThree.WeightedLowAnchors
