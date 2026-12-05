module

public import Mathlib.Tactic

public section
namespace DigitSquares

/-- The digits u,v and their increments all fit, and the leading digit is positive. -/
def Admits (b : ℕ) : Prop :=
  ∃ u v x y : ℕ, 0 < u ∧ u + 1 < b ∧ v + 1 < b ∧
    x^2 = u*b + v ∧ y^2 = (u+1)*b + (v+1)

private theorem square_mod_four (x : ℕ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 4)
  interval_cases x % 4 <;> decide

private theorem necessary {b : ℕ} (hb : Odd b) (h : Admits b) :
    23 ≤ b ∧ b % 4 = 3 := by
  obtain ⟨u,v,x,y,hu,_,_,hx,hy⟩ := h
  have he : y^2 = x^2 + b + 1 := by nlinarith
  have hx2 : b ≤ x^2 := by nlinarith [Nat.mul_le_mul_right b hu]
  have hb2 := Nat.odd_iff.mp hb
  have hr : b % 4 = 3 := by
    rcases square_mod_four x with h | h <;> rcases square_mod_four y with g | g <;> omega
  have hxy : x < y := by
    by_contra! hn
    nlinarith [Nat.pow_le_pow_left hn 2]
  have hskip : x + 2 ≤ y := by
    by_contra! hn
    have eq : y = x+1 := by omega
    rw [eq] at he
    have : b = 2*x := by nlinarith
    omega
  have hx4 : 4*x+3 ≤ b := by nlinarith [Nat.pow_le_pow_left hskip 2]
  refine ⟨?_, hr⟩
  by_contra! hsmall
  have : x ≤ 4 := by omega
  interval_cases x <;> norm_num at hx2 hx4 <;> omega

/-- All odd bases with a carry-free two-digit square-to-square shift. -/
theorem odd_classification {b : ℕ} (hb : Odd b) :
    Admits b ↔ 23 ≤ b ∧ b % 4 = 3 := by
  refine ⟨necessary hb, ?_⟩
  rintro ⟨hlarge, hmod⟩
  let a := (b-23)/16
  let r := ((b-23)%16)/4
  have eq : b = 16*a + 23 + 4*r := by dsimp [a,r]; omega
  have hr : r ≤ 3 := by dsimp [r]; omega
  refine ⟨a+1, (4*r+1)*a + r^2 + 6*r + 2, 4*a+5+r, 4*a+7+r, by omega, by omega, ?_, ?_, ?_⟩
  · interval_cases r <;> omega
  · rw [eq]; ring
  · rw [eq]; ring

private theorem even_construction {b : ℕ} (h : 4 ≤ b) (he : b % 2 = 0) : Admits b := by
  let s := b/4
  have hs : 0 < s := by dsimp [s]; omega
  by_cases hb : b % 4 = 0
  · have eq : b = 4*s := by dsimp [s]; omega
    exact ⟨s,0,2*s,2*s+1,hs,by omega,by omega,by rw [eq]; ring,by rw [eq]; ring⟩
  · have eq : b = 4*s+2 := by dsimp [s]; omega
    exact ⟨s,2*s+1,2*s+1,2*s+2,hs,by omega,by omega,by rw [eq]; ring,by rw [eq]; ring⟩

/-- The classification for every standard positional base, including base two. -/
theorem classification {b : ℕ} (hb : 2 ≤ b) : Admits b ↔
    (4 ≤ b ∧ b % 2 = 0) ∨ (23 ≤ b ∧ b % 4 = 3) := by
  by_cases he : b % 2 = 0
  · constructor
    · rintro ⟨u,v,x,y,hu,hu',_⟩
      exact Or.inl ⟨by omega,he⟩
    · intro h
      exact even_construction (by omega) he
  · have ho : Odd b := Nat.odd_iff.mpr (by omega)
    rw [odd_classification ho]
    omega

end DigitSquares

#print axioms DigitSquares.odd_classification
#print axioms DigitSquares.classification
