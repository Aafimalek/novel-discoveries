import SixPhase

namespace SixPhase

/-- Value at index j+1 when the term at index 1 is x. -/
def orbit (x : Nat) : Nat → Nat
  | 0 => x
  | j+1 => step (j+2) (orbit x j)

def firstAt (x j : Nat) : Prop :=
  orbit x (j+1) = a (j+2) ∧ ∀ i, i ≤ j → orbit x i ≠ a (i+1)

private def high (n y : Nat) := n+2*y+n%2

private theorem preimage (n y : Nat) : step n (high n y) = y := by
  unfold high step
  split <;> omega

private theorem liftValue (j y : Nat) : ∃ x, 1 < x ∧ orbit x (j+1) = y := by
  induction j generalizing y with
  | zero => exact ⟨high 2 y, by unfold high; omega, preimage 2 y⟩
  | succ j ih =>
    obtain ⟨x,hx,he⟩ := ih (high (j+3) y)
    exact ⟨x,hx,by change step (j+3) (orbit x (j+1)) = y; rw [he, preimage]⟩

private theorem together {x i : Nat} (h : orbit x i = a (i+1)) (d : Nat) :
    orbit x (i+d) = a (i+d+1) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    change step (i+d+2) (orbit x (i+d)) = step (i+d+2) (a (i+d+1))
    rw [ih]

private theorem alternative {j : Nat} (hj : 1 ≤ j) :
    (∃ x, 1 < x ∧ firstAt x j) ↔
      ∃ y, y ≠ a (j+1) ∧ step (j+2) y = a (j+2) := by
  constructor
  · rintro ⟨x,_,he,early⟩
    exact ⟨orbit x j,early j (by omega),he⟩
  · rintro ⟨y,hy,hs⟩
    obtain ⟨v,rfl⟩ : ∃ v, j=v+1 := ⟨j-1,by omega⟩
    obtain ⟨x,hx,reach⟩ := liftValue v y
    refine ⟨x,hx,?_,?_⟩
    · change step (v+3) (orbit x (v+1)) = _
      rw [reach]; exact hs
    · intro i hi he
      have old := together he (v+1-i)
      rw [show i+(v+1-i) = v+1 by omega, reach] at old
      exact hy old

/-- Among indices N >= 12, exactly N = 4 mod 6 cannot be a first meeting. -/
theorem first_meeting_spectrum {j : Nat} (hj : 10 ≤ j) :
    (∃ x, 1 < x ∧ firstAt x j) ↔ (j+2)%6 ≠ 4 := by
  rw [alternative (by omega)]
  let k := (j-10)/6
  have lo : 6*k+10 ≤ j := by dsimp [k]; omega
  have hi : j ≤ 6*k+15 := by dsimp [k]; omega
  have prev := (six_phases k).2.2.2.2.2
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := six_phases (k+1)
  simp only [Nat.mul_succ,Nat.add_assoc] at h0 h1 h2 h3 h4 h5
  constructor
  · rintro ⟨y,hy,he⟩ bad
    have index : j=6*k+14 := by omega
    rw [index,h3] at hy
    rw [index,h4] at he
    unfold step at he
    split at he <;> omega
  · intro good
    by_cases initial : j=6*k+10
    · refine ⟨2*k+8,?_,?_⟩
      · rw [initial,prev]; omega
      · rw [initial,h0]; unfold step; split <;> omega
    · refine ⟨high (j+2) (a (j+2)), ?_, preimage _ _⟩
      have indices : j=6*k+11 ∨ j=6*k+12 ∨ j=6*k+13 ∨ j=6*k+15 := by omega
      unfold high
      rcases indices with h|h|h|h <;> rw [h] <;>
        first | rw [h0,h1]; omega | rw [h1,h2]; omega | rw [h2,h3]; omega | rw [h4,h5]; omega

end SixPhase

#print axioms SixPhase.first_meeting_spectrum
