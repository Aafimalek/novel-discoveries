import PhiBounds

/-!
# Family bounds summed over rows

Each label family's row sum is bounded by the length of an interval of rows
(steps differing by one, and pairs into the next row) or by a single row
(equal steps). The adjacency shape lemmas turn the position equation between
consecutive rows into a linear relation.
-/

namespace Golomb.AW
open Golomb

/-- Steps `s = s' + 1`: rows meeting the label condition lie in `[lo, hi]`. -/
theorem famDown (b s n b' s' n' : Nat → Nat) (d ℓ lo hi R : Nat) (hs : ∀ r, s r = s' r + 1)
    (conf : ∀ r, 1 ≤ r → r ≤ R →
      (b r + d ≤ b' r + ℓ * s' r ∧ b' r + ℓ * s' r - (b r + d) < n r ∧
        b' r + ℓ * s' r - (b r + d) + ℓ < n' r) → lo ≤ r ∧ r ≤ hi) :
    rsum (fun r => labelW (b r) (s r) (n r) (b' r) (s' r) (n' r) d ℓ) R ≤ hi + 1 - lo := by
  refine Nat.le_trans (rsum_mono _ (fun r => if (b r + d ≤ b' r + ℓ * s' r ∧
      b' r + ℓ * s' r - (b r + d) < n r ∧ b' r + ℓ * s' r - (b r + d) + ℓ < n' r) then 1 else 0)
    R (fun r _ _ => by rw [hs r]; exact labelW_down _ _ _ _ _ _ _)) ?_
  exact rsum_interval _ lo hi R conf

/-- Steps `s' = s + 1`. -/
theorem famUp (b s n b' s' n' : Nat → Nat) (d ℓ lo hi R : Nat) (hs : ∀ r, s' r = s r + 1)
    (conf : ∀ r, 1 ≤ r → r ≤ R →
      (b' r + ℓ * (s r + 1) ≤ b r + d ∧ b r + d - (b' r + ℓ * (s r + 1)) < n r ∧
        b r + d - (b' r + ℓ * (s r + 1)) + ℓ < n' r) → lo ≤ r ∧ r ≤ hi) :
    rsum (fun r => labelW (b r) (s r) (n r) (b' r) (s' r) (n' r) d ℓ) R ≤ hi + 1 - lo := by
  refine Nat.le_trans (rsum_mono _ (fun r => if (b' r + ℓ * (s r + 1) ≤ b r + d ∧
      b r + d - (b' r + ℓ * (s r + 1)) < n r ∧ b r + d - (b' r + ℓ * (s r + 1)) + ℓ < n' r)
      then 1 else 0)
    R (fun r _ _ => by rw [hs r]; exact labelW_up _ _ _ _ _ _ _)) ?_
  exact rsum_interval _ lo hi R conf

/-- Equal steps: the label condition pins down the row; `n' - ℓ` pairs there. -/
theorem famEq (b s n b' n' : Nat → Nat) (d ℓ R : Nat) :
    rsum (fun r => labelW (b r) (s r) (n r) (b' r) (s r) (n' r) d ℓ) R ≤
      rsum (fun r => if b r + d = b' r + ℓ * s r then n' r - ℓ else 0) R :=
  rsum_mono _ _ R (fun r _ _ => labelW_equal _ _ _ _ _ _ _)

/-- Pairs into the next row: rows meeting the condition lie in `[lo, hi]`. -/
theorem famAdj (b s n B s'' n'' : Nat → Nat) (d σ lo hi R : Nat) (hs : ∀ r, 1 ≤ r → s'' r < s r)
    (conf : ∀ r, 1 ≤ r → r ≤ R → (∃ i, i < n r ∧ ∃ j, j < n'' r ∧ j + r = σ + i ∧
        b r + i * s r + d = B r + j * s'' r) → lo ≤ r ∧ r ≤ hi) :
    rsum (fun r => labelA (b r) (s r) (n r) (B r) (s'' r) (n'' r) d r σ) R ≤ hi + 1 - lo := by
  refine Nat.le_trans (rsum_mono _ (fun r => if (∃ i, i < n r ∧ ∃ j, j < n'' r ∧ j + r = σ + i ∧
      b r + i * s r + d = B r + j * s'' r) then 1 else 0)
    R (fun r h1 _ => labelA_le _ _ _ _ _ _ _ _ _ (hs r h1))) ?_
  exact rsum_interval _ lo hi R conf

end Golomb.AW
