import WeightedClipping
import AntitonePrefixDraft

namespace WidthThree.WeightedLowAnchors

open WidthThree.JointPool

private theorem weighted_sum_cons (p q x y k w : Nat) (layers : List (Nat × Nat)) :
    p * cappedSum x ((k,w) :: layers) + q * cappedSum y ((k,w) :: layers) =
      w * clipped p q x y k + (p * cappedSum x layers + q * cappedSum y layers) := by
  simp only [cappedSum, clipped, Nat.mul_add]
  calc
    p * (w * min x k) + p * cappedSum x layers +
        (q * (w * min y k) + q * cappedSum y layers) =
        w * (p * min x k) + w * (q * min y k) +
          (p * cappedSum x layers + q * cappedSum y layers) := by
      rw [Nat.mul_left_comm p w, Nat.mul_left_comm q w]
      ac_rfl
    _ = _ := by rfl

/-- Any pointwise inequality of clipped weighted ranks lifts to all finite
nonnegative weights on prefix layers. -/
theorem weighted_capped_sum (m n p q a b x y r s : Nat)
    (layers : List (Nat × Nat))
    (pointwise : ∀ k, m * clipped p q x y k ≤ n * clipped a b r s k) :
    m * (p * cappedSum x layers + q * cappedSum y layers) ≤
      n * (a * cappedSum r layers + b * cappedSum s layers) := by
  induction layers with
  | nil => simp [cappedSum]
  | cons hd tl ih =>
    rcases hd with ⟨k,w⟩
    have factor (scale first tail : Nat) :
        scale * (w * first + tail) = w * (scale * first) + scale * tail := by
      rw [Nat.mul_add scale (w * first) tail, Nat.mul_left_comm scale w]
    rw [weighted_sum_cons, weighted_sum_cons, factor, factor]
    exact Nat.add_le_add (Nat.mul_le_mul_left w (pointwise k)) ih

/-- The clipped anchor budget implies the weighted count inequality for
an actual antitone list of cut bins. -/
theorem weighted_anchor_prefix_counts (u alpha beta p q x y r s : Nat)
    (hu : 0 < u) (ha : alpha ≤ u) (hb : beta ≤ u)
    (order : (u - alpha ≤ r ∧ u ≤ s) ∨ (u ≤ r ∧ u - beta ≤ s))
    (head : (alpha + beta) * (p * x + q * y) + 2 * (p + q) * (alpha * beta)
      ≤ 2 * (p + q) * ((alpha + beta) * u))
    (bins : List Nat) (antitone : binsAntitone bins) :
    (alpha + beta) * (p * prefixCount x bins + q * prefixCount y bins) ≤
      2 * (p + q) * (beta * prefixCount r bins + alpha * prefixCount s bins) := by
  simp only [prefixCount_eq_cappedSum _ _ antitone]
  exact weighted_capped_sum (alpha + beta) (2 * (p + q)) p q beta alpha x y r s
    (layersOf bins) (weighted_anchor_clipping u alpha beta p q x y r s hu ha hb order head)

#print axioms weighted_capped_sum
#print axioms weighted_anchor_prefix_counts

end WidthThree.WeightedLowAnchors
