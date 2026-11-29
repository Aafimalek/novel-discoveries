import Std

namespace WidthThree.WeightedLowAnchors

/-- Weighted prefix counts at two fixed ranks. The weights are unnormalized. -/
def clipped (p q x y k : Nat) : Nat := p * min x k + q * min y k

/-- A shorter clipping threshold retains at least its proportional share. -/
theorem clip_scale (r k u : Nat) (hk : k ≤ u) :
    k * min r u ≤ u * min r k := by
  by_cases hr : r ≤ k
  · rw [Nat.min_eq_left (Nat.le_trans hr hk), Nat.min_eq_left hr]
    exact Nat.mul_le_mul_right r hk
  · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hr)), Nat.mul_comm u k]
    exact Nat.mul_le_mul_left k (Nat.min_le_right r u)

theorem clipped_scale (p q x y k u : Nat) (hk : k ≤ u) :
    k * clipped p q x y u ≤ u * clipped p q x y k := by
  have hp := Nat.mul_le_mul_left p (clip_scale x k u hk)
  have hq := Nat.mul_le_mul_left q (clip_scale y k u hk)
  have sum := Nat.add_le_add hp hq
  simp only [clipped, Nat.mul_add]
  simpa only [Nat.mul_left_comm] using sum

theorem clipped_mono (p q x y k u : Nat) (hk : k ≤ u) :
    clipped p q x y k ≤ clipped p q x y u := by
  have mono : ∀ r, min r k ≤ min r u := fun r => Nat.le_min.mpr
    ⟨Nat.min_le_left r k, Nat.le_trans (Nat.min_le_right r k) hk⟩
  exact Nat.add_le_add (Nat.mul_le_mul_left p (mono x)) (Nat.mul_le_mul_left q (mono y))

/-- Every pair of nonnegative weights pays at least the normalized harmonic
deficit. The weights beta and alpha attain the estimate. -/
theorem weighted_deficit_optimum (alpha beta p q : Nat) :
    (p + q) * (alpha * beta) ≤ (alpha + beta) * max (p * alpha) (q * beta) := by
  let m := max (p * alpha) (q * beta)
  calc
    (p + q) * (alpha * beta) = beta * (p * alpha) + alpha * (q * beta) := by
      rw [Nat.add_mul]
      ac_rfl
    _ ≤ beta * m + alpha * m := Nat.add_le_add
      (Nat.mul_le_mul_left beta (Nat.le_max_left _ _))
      (Nat.mul_le_mul_left alpha (Nat.le_max_right _ _))
    _ = (alpha + beta) * m := by rw [Nat.add_mul, Nat.add_comm]

theorem weighted_deficit_attained (alpha beta : Nat) :
    max (beta * alpha) (alpha * beta) = alpha * beta := by
  rw [Nat.mul_comm beta alpha, Nat.max_self]

private theorem split_product (a b u : Nat) (ha : a ≤ u) :
    b * (u - a) + a * u + a * b = (a + b) * u := by
  have e : b * (u - a) + a * b = b * u := by
    rw [Nat.mul_comm a b, ← Nat.mul_add, Nat.sub_add_cancel ha]
  rw [Nat.add_mul, ← e]
  ac_rfl

/-- With weights beta on the first anchor and alpha on the second, either
permitted rank order attains at least the common clipped budget. -/
theorem weighted_anchor_budget (u alpha beta r s : Nat)
    (ha : alpha ≤ u) (hb : beta ≤ u)
    (order : (u - alpha ≤ r ∧ u ≤ s) ∨ (u ≤ r ∧ u - beta ≤ s)) :
    (alpha + beta) * u ≤ clipped beta alpha r s u + alpha * beta := by
  rcases order with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · have er : u - alpha ≤ min r u := Nat.le_min.mpr ⟨hr, Nat.sub_le u alpha⟩
    rw [← split_product alpha beta u ha]
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left beta er)
        (Nat.mul_le_mul_left alpha (Nat.le_min.mpr ⟨hs, Nat.le_refl u⟩))) _
  · have es : u - beta ≤ min s u := Nat.le_min.mpr ⟨hs, Nat.sub_le u beta⟩
    have h := Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left alpha es)
        (Nat.mul_le_mul_left beta (Nat.le_min.mpr ⟨hr, Nat.le_refl u⟩))) (beta * alpha)
    rw [split_product beta alpha u hb] at h
    simpa only [clipped, Nat.add_comm, Nat.mul_comm] using h

/-- Clear the anchor denominator. If the full head ranks fit the budget,
then the same four fixed weights work at every clipping threshold. -/
theorem weighted_anchor_clipping (u alpha beta p q x y r s : Nat)
    (hu : 0 < u) (ha : alpha ≤ u) (hb : beta ≤ u)
    (order : (u - alpha ≤ r ∧ u ≤ s) ∨ (u ≤ r ∧ u - beta ≤ s))
    (head : (alpha + beta) * (p * x + q * y) + 2 * (p + q) * (alpha * beta)
      ≤ 2 * (p + q) * ((alpha + beta) * u)) (k : Nat) :
    (alpha + beta) * clipped p q x y k ≤ 2 * (p + q) * clipped beta alpha r s k := by
  have budget := weighted_anchor_budget u alpha beta r s ha hb order
  by_cases hk : k ≤ u
  · have a := Nat.mul_le_mul_left alpha hb
    have b := Nat.mul_le_mul_left beta ha
    rw [Nat.mul_comm beta alpha] at b
    have cross : 2 * (alpha * beta) ≤ (alpha + beta) * u := by
      rw [Nat.add_mul]
      omega
    have two : (alpha + beta) * u ≤ 2 * clipped beta alpha r s u := by omega
    have proportional := clipped_scale beta alpha r s k u hk
    have count : (alpha + beta) * k ≤ 2 * clipped beta alpha r s k := by
      apply Nat.le_of_mul_le_mul_left ?_ hu
      calc
        u * ((alpha + beta) * k) = k * ((alpha + beta) * u) := by ac_rfl
        _ ≤ k * (2 * clipped beta alpha r s u) := Nat.mul_le_mul_left k two
        _ = 2 * (k * clipped beta alpha r s u) := by ac_rfl
        _ ≤ 2 * (u * clipped beta alpha r s k) := Nat.mul_le_mul_left 2 proportional
        _ = u * (2 * clipped beta alpha r s k) := by ac_rfl
    have head_clip : clipped p q x y k ≤ (p + q) * k := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left p (Nat.min_le_right x k))
        (Nat.mul_le_mul_left q (Nat.min_le_right y k))
    calc
      (alpha + beta) * clipped p q x y k
          ≤ (alpha + beta) * ((p + q) * k) := Nat.mul_le_mul_left _ head_clip
      _ = (p + q) * ((alpha + beta) * k) := by ac_rfl
      _ ≤ (p + q) * (2 * clipped beta alpha r s k) := Nat.mul_le_mul_left _ count
      _ = 2 * (p + q) * clipped beta alpha r s k := by ac_rfl
  · have move := Nat.mul_le_mul_left (2 * (p + q))
        (Nat.le_trans budget
          (Nat.add_le_add_right (clipped_mono beta alpha r s u k (by omega)) _))
    rw [Nat.mul_add (2 * (p + q)) (clipped beta alpha r s k) (alpha * beta)] at move
    have head_clip : clipped p q x y k ≤ p * x + q * y :=
      Nat.add_le_add (Nat.mul_le_mul_left p (Nat.min_le_left x k))
        (Nat.mul_le_mul_left q (Nat.min_le_left y k))
    exact Nat.le_trans (Nat.mul_le_mul_left _ head_clip) (by omega)

#print axioms clip_scale
#print axioms weighted_deficit_optimum
#print axioms weighted_deficit_attained
#print axioms weighted_anchor_budget
#print axioms weighted_anchor_clipping

end WidthThree.WeightedLowAnchors
