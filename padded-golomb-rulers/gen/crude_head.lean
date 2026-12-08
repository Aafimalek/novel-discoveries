import BandCore

/-!
# Large distances: a uniform bound for `d ≥ 264 h`

For large `d` the label windows grow with `d/h`, so the band certificates do
not apply. Here every label is symbolic:

* a row has at most one label per phase pair with unequal steps, and at most
  one label per phase pair into the next row;
* an equal-step (spike) family pins its row, so each label contributes at
  most `h - ℓ`;
* longer jumps start in the first `A` rows.

With `Q = d / (12 h)` the windows, far rows and boundary allowance are linear
in `Q`, and the resulting quadratic inequality holds once `Q ≥ 22`.
-/

namespace Golomb.AW
open Golomb

theorem lsum_eq_zero (f : Nat → Nat) (L₀ m : Nat) (z : ∀ ℓ, L₀ ≤ ℓ → ℓ < L₀ + m → f ℓ = 0) :
    lsum f L₀ m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [lsum]
    rw [z (L₀ + m) (by omega) (by omega), ih (fun ℓ h1 h2 => z ℓ h1 (by omega))]

/-- At most one term of a 0/1 window sum is nonzero. -/
theorem lsum_le_one (f : Nat → Nat) (L₀ m : Nat) (le1 : ∀ ℓ, f ℓ ≤ 1)
    (uniq : ∀ ℓ ℓ', L₀ ≤ ℓ → ℓ < ℓ' → ℓ' < L₀ + m → f ℓ = 0 ∨ f ℓ' = 0) :
    lsum f L₀ m ≤ 1 := by
  induction m with
  | zero => simp [lsum]
  | succ m ih =>
    simp only [lsum]
    have ih' := ih (fun ℓ ℓ' h1 h2 h3 => uniq ℓ ℓ' h1 h2 (by omega))
    by_cases z : f (L₀ + m) = 0
    · omega
    · have rest : lsum f L₀ m = 0 := lsum_eq_zero f L₀ m (fun ℓ h1 h2 => by
        rcases uniq ℓ (L₀ + m) h1 (by omega) (by omega) with e | e
        · exact e
        · exact absurd e z)
      have := le1 (L₀ + m)
      omega

theorem lsum_le_mul (f : Nat → Nat) (L₀ m G : Nat) (le : ∀ ℓ, L₀ ≤ ℓ → ℓ < L₀ + m → f ℓ ≤ G) :
    lsum f L₀ m ≤ m * G := by
  induction m with
  | zero => simp [lsum]
  | succ m ih =>
    simp only [lsum]
    have := le (L₀ + m) (by omega) (by omega)
    have := ih (fun ℓ h1 h2 => le ℓ h1 (by omega))
    rw [Nat.succ_mul]; omega

theorem rsum_one (R : Nat) : rsum (fun _ => 1) R = R := by
  induction R with
  | zero => rfl
  | succ R ih => simp only [rsum, ih]; omega

/-- Steps `s' + 1` and `s'`: one label per row. -/
theorem lsum_labelW_down (b s' n b' n' d L₀ m : Nat) (hn : n ≤ s') :
    lsum (fun ℓ => labelW b (s'+1) n b' s' n' d ℓ) L₀ m ≤ 1 := by
  apply lsum_le_one
  · intro ℓ; have := labelW_down b s' n b' n' d ℓ; split at this <;> omega
  · intro ℓ ℓ' _ lt _
    have a := labelW_down b s' n b' n' d ℓ
    have a' := labelW_down b s' n b' n' d ℓ'
    have m : (ℓ+1)*s' ≤ ℓ'*s' := Nat.mul_le_mul_right s' (by omega)
    rw [Nat.succ_mul] at m
    split at a <;> split at a' <;> omega

/-- Steps `s` and `s + 1`: one label per row. -/
theorem lsum_labelW_up (b s n b' n' d L₀ m : Nat) (hn : n ≤ s + 1) :
    lsum (fun ℓ => labelW b s n b' (s+1) n' d ℓ) L₀ m ≤ 1 := by
  apply lsum_le_one
  · intro ℓ; have := labelW_up b s n b' n' d ℓ; split at this <;> omega
  · intro ℓ ℓ' _ lt _
    have a := labelW_up b s n b' n' d ℓ
    have a' := labelW_up b s n b' n' d ℓ'
    have m : (ℓ+1)*(s+1) ≤ ℓ'*(s+1) := Nat.mul_le_mul_right (s+1) (by omega)
    rw [Nat.succ_mul] at m
    split at a <;> split at a' <;> omega

/-- Pairs into the next row: one label per row. -/
theorem lsum_labelA (b s n B s'' n'' d a L₀ m : Nat) (hs : s'' < s) (hs0 : 0 < s'')
    (hk : (n - 1) * (s - s'') < s'') :
    lsum (fun σ => labelA b s n B s'' n'' d a σ) L₀ m ≤ 1 := by
  apply lsum_le_one
  · intro σ; have := labelA_le b s n B s'' n'' d a σ hs; split at this <;> omega
  · intro σ σ' _ lt _
    have c := labelA_le b s n B s'' n'' d a σ hs
    have c' := labelA_le b s n B s'' n'' d a σ' hs
    split at c
    · split at c'
      · next h1 h2 =>
        exfalso
        obtain ⟨i, hi, j, hj, e1, q1⟩ := h1
        obtain ⟨i', hi', j', hj', e2, q2⟩ := h2
        obtain ⟨τ, hτ⟩ : ∃ τ, σ' = σ + τ + 1 := ⟨σ' - σ - 1, by omega⟩
        by_cases ii : i ≤ i'
        · obtain ⟨δ, rfl⟩ : ∃ δ, i' = i + δ := ⟨i' - i, by omega⟩
          have hj' : j' = j + τ + 1 + δ := by omega
          subst hj'
          have x1 : (i + δ) * s = i * s + δ * s := Nat.add_mul i δ s
          have x2 : (j + τ + 1 + δ) * s'' = j * s'' + τ * s'' + s'' + δ * s'' := by
            simp only [Nat.add_mul, Nat.one_mul]
          have x3 : δ * s = δ * s'' + δ * (s - s'') := by
            rw [← Nat.mul_add]; congr 1; omega
          have x4 : δ * (s - s'') ≤ (n - 1) * (s - s'') := Nat.mul_le_mul_right _ (by omega)
          omega
        · obtain ⟨δ, hδ⟩ : ∃ δ, i = i' + δ + 1 := ⟨i - i' - 1, by omega⟩
          subst hδ
          have hj : j + τ + 1 = j' + δ + 1 := by omega
          have x1 : (i' + δ + 1) * s = i' * s + (δ + 1) * s := by
            rw [Nat.add_assoc, Nat.add_mul]
          have x2 : (j + τ + 1) * s'' = (j' + δ + 1) * s'' := by rw [hj]
          have x3 : (j + τ + 1) * s'' = j * s'' + τ * s'' + s'' := by
            simp only [Nat.add_mul, Nat.one_mul]
          have x4 : (j' + δ + 1) * s'' = j' * s'' + (δ + 1) * s'' := by
            rw [Nat.add_assoc, Nat.add_mul]
          have x5 : (δ + 1) * s'' ≤ (δ + 1) * s := Nat.mul_le_mul_left _ (by omega)
          omega
      · omega
    · omega

/-- A family whose condition holds in at most one row. -/
theorem rsum_unique_le (C : Nat → Prop) [DecidablePred C] (g : Nat → Nat) (R G : Nat)
    (uniq : ∀ r r', 1 ≤ r → r < r' → r' ≤ R → C r → C r' → False)
    (bd : ∀ r, 1 ≤ r → r ≤ R → C r → g r ≤ G) :
    rsum (fun r => if C r then g r else 0) R ≤ G := by
  by_cases ex : ∃ r, 1 ≤ r ∧ r ≤ R ∧ C r
  · obtain ⟨r₀, h1, h2, c₀⟩ := ex
    refine spikeBound1 C g r₀ R G (fun r a b c => ?_) (fun _ _ => bd r₀ h1 h2 c₀)
    rcases Nat.lt_trichotomy r r₀ with lt | eq | gt
    · exact (uniq r r₀ a lt h2 c c₀).elim
    · exact eq
    · exact (uniq r₀ r h1 gt b c₀ c).elim
  · have := rsum_zero_of_not C g R (fun r a b c => ex ⟨r, a, b, c⟩)
    omega

