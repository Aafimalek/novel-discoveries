/- Standalone static draft. No Mathlib, project imports, or computation. -/
import Init

namespace WidthThree.OrdinalPrefix

/-- Bool chooses one of the two fixed maxima of the preceding prefix. -/
def selectRank (b : Bool) (r₁ r₂ : Nat) : Nat :=
  if b then r₁ else r₂

/-- Lower rank sum of the two maxima when at least one is last. -/
theorem two_maxima_rank_baseline {h d₁ d₂ r₁ r₂ : Nat}
    (h₁ : d₁ ≤ r₁) (h₂ : d₂ ≤ r₂) (hLast : r₁ = h ∨ r₂ = h) :
    h+min d₁ d₂ ≤ r₁+r₂ := by
  have hd₁ := Nat.min_le_left d₁ d₂
  have hd₂ := Nat.min_le_right d₁ d₂
  rcases hLast with h | h <;> omega

/-- Size-only lower bound from choosing both maxima or repeating one. -/
def prefixCredit (h d₁ d₂ : Nat) : Nat :=
  max (h+min d₁ d₂) (2*max d₁ d₂)

/-- The anchor choices precede the universal ranking quantifier. -/
theorem exists_fixed_prefix_anchors {I : Type u} (ρ₁ ρ₂ : I → Nat)
    (h d₁ d₂ : Nat)
    (h₁ : ∀ R, d₁ ≤ ρ₁ R) (h₂ : ∀ R, d₂ ≤ ρ₂ R)
    (hLast : ∀ R, ρ₁ R = h ∨ ρ₂ R = h) :
    ∃ a b : Bool, ∀ R, prefixCredit h d₁ d₂ ≤
      selectRank a (ρ₁ R) (ρ₂ R) + selectRank b (ρ₁ R) (ρ₂ R) := by
  by_cases hs : 2*max d₁ d₂ ≤ h+min d₁ d₂
  · refine ⟨true,false,fun R => ?_⟩
    change max (h+min d₁ d₂) (2*max d₁ d₂) ≤ ρ₁ R+ρ₂ R
    rw [Nat.max_eq_left hs]
    exact two_maxima_rank_baseline (h₁ R) (h₂ R) (hLast R)
  · have hs' : h+min d₁ d₂ ≤ 2*max d₁ d₂ := by omega
    by_cases hd : d₂ ≤ d₁
    · refine ⟨true,true,fun R => ?_⟩
      change max (h+min d₁ d₂) (2*max d₁ d₂) ≤ ρ₁ R+ρ₁ R
      rw [Nat.max_eq_right hs',Nat.max_eq_left hd]
      have hr := h₁ R
      omega
    · have hd' : d₁ ≤ d₂ := by omega
      refine ⟨false,false,fun R => ?_⟩
      change max (h+min d₁ d₂) (2*max d₁ d₂) ≤ ρ₂ R+ρ₂ R
      rw [Nat.max_eq_right hs',Nat.max_eq_right hd']
      have hr := h₂ R
      omega

theorem prefixCredit_ge_first_head (h d₁ d₂ : Nat)
    (h₁ : 1 ≤ d₁) (h₂ : 1 ≤ d₂) :
    h+1 ≤ prefixCredit h d₁ d₂ := by
  have hn : 1 ≤ min d₁ d₂ := by
    by_cases hd : d₁ ≤ d₂
    · simpa only [Nat.min_eq_left hd] using h₁
    · have hd' : d₂ ≤ d₁ := by omega
      simpa only [Nat.min_eq_right hd'] using h₂
  exact Nat.le_trans (by omega : h+1 ≤ h+min d₁ d₂) (Nat.le_max_left _ _)

#print axioms two_maxima_rank_baseline
#print axioms exists_fixed_prefix_anchors
#print axioms prefixCredit_ge_first_head

end WidthThree.OrdinalPrefix
