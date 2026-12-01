import LatinGap

/-!
# The minimum frequency of a small maximal design

A linear saturated order-6 design of size `N < 18` has minimum frequency one
or two: frequency zero is excluded by the matching bound of `LatinGap`
(`2N ≥ 36`), and minimum frequency three or more would give `N ≥ 18`.
-/

namespace LatinGap.Small

open Finset

/-- Three coordinates different from a given one, pairwise distinct. -/
theorem exists_other_three (c : Coord) :
    ∃ i j k : Coord, c ≠ i ∧ c ≠ j ∧ c ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  fin_cases c
  · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Below size 18 the minimum frequency is one or two, and it is attained. -/
theorem min_freq_one_or_two {D : Design 6} (hL : Linear D) (hS : Saturated D)
    (hN : D.card < 18) :
    ∃ m, (m = 1 ∨ m = 2) ∧ (∀ y, m ≤ freq D y) ∧ ∃ x, freq D x = m := by
  classical
  obtain ⟨x, -, hx⟩ := exists_min_image (univ : Finset (Label 6)) (freq D) univ_nonempty
  have hmin : ∀ y, freq D x ≤ freq D y := fun y => hx y (mem_univ y)
  refine ⟨freq D x, ?_, hmin, x, rfl⟩
  rcases Nat.lt_or_ge (freq D x) 3 with h3 | h3
  · rcases Nat.eq_zero_or_pos (freq D x) with h0 | h0
    · exfalso
      obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := exists_other_three x.1
      obtain ⟨t, -, hb, -⟩ := matching_frequency_bound hL hS h0 (fun y => h0 ▸ hmin y)
        hi hj hk hij hik hjk
      simp only [Nat.sub_zero] at hb
      omega
    · omega
  · exfalso
    have hs := sum_freq D (0 : Coord)
    have hle : ∑ _a : Fin 6, 3 ≤ ∑ a : Fin 6, freq D (0, a) :=
      sum_le_sum fun a _ => le_trans h3 (hmin _)
    simp at hle
    omega

end LatinGap.Small

#print axioms LatinGap.Small.min_freq_one_or_two
