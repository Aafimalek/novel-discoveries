import Std

/-!
Carry-free square shifts of every length 4k + 2 in base 47.
All digit positions are numbered from zero, starting at the units digit.
-/

namespace LongShifts

def Shift (L x y : Nat) : Prop :=
  47^(L-1) ≤ x^2 ∧ x^2 < 47^L ∧ 47^(L-1) ≤ y^2 ∧ y^2 < 47^L ∧
  ∀ j < L, y^2 / 47^j % 47 = x^2 / 47^j % 47 + 1

/-- The two residues alternate starting at exponent one. -/
private theorem odd_residue (k : Nat) : 47^(2*k+1) % 17296 = 47 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega, Nat.pow_add, Nat.mul_mod, ih]

private theorem residues {r : Nat} (hr : 0 < r) :
    47^r % 17296 = 47 ∨ 47^r % 17296 = 2209 := by
  have h := odd_residue ((r-1)/2)
  rcases (show r = 2*((r-1)/2)+1 ∨ r = 2*((r-1)/2)+1+1 by omega) with e | e
  · exact .inl (by rw [e]; exact h)
  · right
    rw [e, Nat.pow_succ, Nat.mul_mod, h]

/-- If the next digit were 46, the scaled quotient would be just
below a multiple of 47 * 8464, hence also of 17296 = 47 * 368. -/
private theorem safe {z p : Nat} (hp : 0 < p)
    (h : (8464*z / p) % 17296 < 8832) : z / p % 47 < 46 := by
  have he : 8464*z / p = 8464*(z/p) + 8464*(z%p)/p := by
    conv => lhs; rw [← Nat.div_add_mod z p]
    rw [Nat.mul_add, Nat.mul_left_comm 8464 p, Nat.add_comm, Nat.add_mul_div_left _ _ hp,
      Nat.add_comm]
  have ht : 8464*(z%p)/p < 8464 :=
    (Nat.div_lt_iff_lt_mul hp).mpr (Nat.mul_lt_mul_of_pos_left
      (Nat.mod_lt z hp) (by decide))
  have hq := Nat.div_add_mod (z/p) 47
  have hd := Nat.div_add_mod (8464*z/p) 17296
  -- If z/p = 47a + 46, the scaled quotient has quotient 23a + 22.
  by_cases hb : 8464*z/p/17296 ≤ 23*(z/p/47)+22
  · have low : 8464*(z/p) ≤ 8464*z/p := he.symm ▸ Nat.le_add_right _ _
    omega
  · omega

private theorem high_residue {r t : Nat} (hr : 0 < r) (ht : t ≤ 1675) :
    (441*47^r + t) % 17296 < 8832 := by
  rw [Nat.add_mod, Nat.mul_mod]
  rcases residues hr with h | h <;> rw [h] <;> omega

private theorem low_residue {r t : Nat} (k : Nat) (hr : 0 < r) (ht : t ≤ 625) :
    ((441*47^(2*k+1)+1050)*47^r + t) % 17296 < 8832 := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (441*_) 1050, Nat.mul_mod 441, odd_residue]
  rcases residues hr with h | h <;> rw [h] <;> omega

/-- The upper and lower halves leave different tails after division.
In either half the tail is too small to reach the forbidden interval. -/
private theorem no_carry (k m z : Nat) (hm : m = 2*k+1)
    (hz : 8464*z = 441*47^(m+m) + 1050*47^m + 625)
    (j : Nat) (hj : j < m+m) : z / 47^j % 47 < 46 := by
  have hp : 0 < 47^j := Nat.pow_pos (by decide)
  apply safe hp
  rw [hz]
  by_cases h : m ≤ j
  · let r := m+m-j
    have hr : 0 < r := by omega
    have e : 47^(m+m) = 47^j * 47^r := by rw [← Nat.pow_add, show j+r=m+m by omega]
    have ht : (1050*47^m+625)/47^j ≤ 1675 := by
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 47) h
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      omega
    rw [e, Nat.mul_left_comm 441, Nat.add_assoc, Nat.add_comm,
      Nat.add_mul_div_left _ _ hp, Nat.add_comm]
    exact high_residue hr ht
  · let r := m-j
    have hr : 0 < r := by omega
    have e : 47^m = 47^j * 47^r := by rw [← Nat.pow_add, show j+r=m by omega]
    have eq : 441*47^(m+m) + 1050*47^m = 47^j * ((441*47^m+1050)*47^r) := by
      rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul, e]
      grind
    have ht : 625 / 47^j ≤ 625 := Nat.div_le_self _ _
    rw [eq, Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.add_comm, hm]
    exact low_residue k hr ht

/-- Subtracting the two squares gives the base-47 repunit.
Strip a digit at a time to turn that identity into a pointwise shift. -/
private theorem shift_digits {L u v : Nat} (h : 46*v + 1 = 46*u + 47^L)
    (hs : ∀ j < L, u / 47^j % 47 < 46) :
    ∀ j < L, v / 47^j % 47 = u / 47^j % 47 + 1 := by
  induction L generalizing u v with
  | zero => intro j hj; omega
  | succ L ih =>
    have h0 := hs 0 (by omega)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    rw [Nat.pow_succ] at h
    have hu := Nat.div_add_mod u 47
    have hv := Nat.div_add_mod v 47
    have e : 46*(v/47)+1 = 46*(u/47)+47^L := by
      by_cases he : 46*(v/47)+1 ≤ 46*(u/47)+47^L
      · by_cases hl : 46*(v/47)+1 < 46*(u/47)+47^L <;> omega
      · omega
    intro j hj
    cases j with
    | zero => simp only [Nat.pow_zero, Nat.div_one]; omega
    | succ j =>
      have ht : ∀ i < L, u/47/47^i % 47 < 46 := by
        intro i hi
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
        exact hs _ (by omega)
      simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 47] using
        ih e ht j (by omega)

def x (k : Nat) := (21*47^(2*k+1)+25)/92
def y (k : Nat) := (25*47^(2*k+1)+21)/92

private theorem roots (k : Nat) :
    92*x k = 21*47^(2*k+1)+25 ∧ 92*y k = 25*47^(2*k+1)+21 := by
  have h := odd_residue k
  have e := Nat.div_add_mod (47^(2*k+1)) 17296
  unfold x y
  omega

private theorem expand {a b q : Nat} (ha : 92*a = 21*q+25) (hb : 92*b = 25*q+21) :
    8464*a^2 = 441*(q*q)+1050*q+625 ∧
    8464*b^2 = 625*(q*q)+1050*q+441 := by
  change 92^2*a^2 = _ ∧ 92^2*b^2 = _
  rw [← Nat.mul_pow, ← Nat.mul_pow, ha, hb]
  constructor <;> grind

private theorem bounds {u v p q t : Nat}
    (hq : 47 ≤ q) (hs : 47*q ≤ p)
    (hu : 8464*u = 441*p+1050*q+625) (hv : 8464*v = 625*p+1050*q+441)
    (hlen : p = t*47) :
    t ≤ u ∧ u < p ∧ t ≤ v ∧ v < p ∧ 46*v + 1 = 46*u + p := by
  grind

/-- Every positive length congruent to two modulo four occurs. -/
theorem family (k : Nat) : Shift (4*k+2) (x k) (y k) := by
  let m := 2*k+1
  have hm : m = 2*k+1 := rfl
  have hq : 47 ≤ 47^m := Nat.pow_le_pow_right (by decide : 0 < 47)
    (show 1 ≤ m by omega)
  have hs : 47*47^m ≤ 47^m * 47^m := Nat.mul_le_mul_right _ hq
  obtain ⟨ha,hb⟩ := roots k
  obtain ⟨hu,hv⟩ := expand ha hb
  change 8464*x k^2 = 441*(47^m*47^m)+1050*47^m+625 at hu
  change 8464*y k^2 = 625*(47^m*47^m)+1050*47^m+441 at hv
  rw [← Nat.pow_add] at hu hv hs
  have hlen : 47^(m+m) = 47^(m+m-1)*47 := by
    rw [← Nat.pow_succ, show (m+m-1).succ = m+m by omega]
  rw [show 4*k+2=m+m by omega]
  obtain ⟨h₁,h₂,h₃,h₄,hd⟩ := bounds hq hs hu hv hlen
  exact ⟨h₁, h₂, h₃, h₄, shift_digits hd (no_carry k m _ hm hu)⟩

/-- The first member beyond five digits. -/
theorem six_digits : Shift 6 23699 28213 := family 1

theorem unbounded (bound : Nat) : ∃ L a b, bound < L ∧ Shift L a b :=
  ⟨4*bound+2, x bound, y bound, by omega, family bound⟩

end LongShifts

#print axioms LongShifts.family
#print axioms LongShifts.six_digits
#print axioms LongShifts.unbounded
