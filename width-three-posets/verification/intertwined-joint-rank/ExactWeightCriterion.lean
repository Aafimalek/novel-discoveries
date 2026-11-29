import Std

namespace WidthThree.Intertwined

/-- The product criterion is the exact feasibility test for fixed weights
satisfying the two extreme head-rank inequalities. -/
theorem gate_product_iff_weights (a b s : Nat) (ha : 0 < a) (hb : 0 < b) :
    a * b <= (a + b) * s <->
      Exists fun p => Exists fun q =>
        0 < p + q /\ p * a <= (p + q) * s /\ q * b <= (p + q) * s := by
  constructor
  · intro h
    refine ⟨b, a, by omega, ?_, ?_⟩
    · rwa [Nat.mul_comm b a, Nat.add_comm b a]
    · rwa [Nat.add_comm b a]
  · rintro ⟨p, q, hpq, hp, hq⟩
    have sum := Nat.add_le_add (Nat.mul_le_mul_left b hp) (Nat.mul_le_mul_left a hq)
    have lhs : b * (p * a) + a * (q * b) = (p + q) * (a * b) := by
      rw [Nat.add_mul]
      ac_rfl
    have rhs : b * ((p + q) * s) + a * ((p + q) * s) = (p + q) * ((a + b) * s) := by
      simp only [Nat.add_mul, Nat.mul_add]
      ac_rfl
    rw [lhs, rhs] at sum
    exact Nat.le_of_mul_le_mul_left sum hpq

#print axioms gate_product_iff_weights

end WidthThree.Intertwined
