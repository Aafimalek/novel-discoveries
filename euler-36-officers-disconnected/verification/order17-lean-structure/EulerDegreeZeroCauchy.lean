import LatinGap
import Mathlib.Algebra.Order.Chebyshev

/-!
# Degree zero: the triangle-free missing-pair graph and Cauchy

This file formalizes the written "Degree zero [analytic]" argument of
`order17-exact/README.md`.  Let `z` be a label of frequency zero and let
`i j k` be the other three coordinates.

* The graph of missing (unused) pairs on `i, j, k` is triangle-free:
  a missing triangle together with `z` would be an insertable word.
* A label `(i,u)` misses exactly `n - freq D (i,u)` labels in each other
  coordinate (linearity).
* For a missing edge `(i,u)(j,v)` the missing neighbours of `u` and `v`
  in `k` are disjoint, so `e(u) + e(v) ≤ n`.
* Summing over the `M` missing edges between `i` and `j` gives
  `∑ e(u)^2 + ∑ e(v)^2 ≤ n M`, while Cauchy gives `M^2 ≤ n ∑ e(u)^2`
  on both sides.  Hence `2 M ≤ n^2`, i.e. `n^2 ≤ 2 |D|`.

For `n = 6` this is `18 ≤ |D|`, so a size-17 design has no label of
frequency zero.  (The repository already contains a different proof of
the same bound, `EulerOfficers.lower_bound_of_unused_label`, via the
matching bound; this file checks the written Cauchy argument itself.)
-/

namespace LatinGap.Structure17
open Finset
open scoped BigOperators

variable {n : ℕ} {D : Design n}

/-- A label of frequency zero forms no used pair. -/
theorem not_used_of_freq_zero {z y : Label n} (hz : freq D z = 0) :
    ¬ Used D z y := by
  rintro ⟨_, w, hw, hwz, _⟩
  have hmem : w ∈ incident D z := mem_filter.mpr ⟨hw, hwz⟩
  rw [freq, card_eq_zero] at hz
  rw [hz] at hmem
  exact absurd hmem (notMem_empty w)

/-- Triangle-freeness of the missing-pair graph on the three coordinates
other than a frequency-zero label: two missing edges at `(i,u)` force the
third pair to be used. -/
theorem missing_triangle_free (hS : Saturated D) {z : Label n} (hz : freq D z = 0)
    {i j k : Coord} (hzi : z.1 ≠ i) (hzj : z.1 ≠ j) (hzk : z.1 ≠ k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {u v w : Fin n}
    (huv : ¬ Used D (i, u) (j, v)) (huw : ¬ Used D (i, u) (k, w)) :
    Used D (j, v) (k, w) :=
  candidate_rectangle (x := z) (y := (i, u)) hS hzi hzj hzk hij hik hjk
    (not_used_of_freq_zero hz)
    ((mem_candidates hzj hij).2 ⟨not_used_of_freq_zero hz, huv⟩)
    ((mem_candidates hzk hik).2 ⟨not_used_of_freq_zero hz, huw⟩)

/-- Along a missing edge the missing degrees sum to at most `n`. -/
theorem missing_degree_sum_le (hD : Linear D) (hS : Saturated D) {z : Label n}
    (hz : freq D z = 0) {i j k : Coord} (hzi : z.1 ≠ i) (hzj : z.1 ≠ j)
    (hzk : z.1 ≠ k) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {u v : Fin n}
    (huv : ¬ Used D (i, u) (j, v)) :
    (n - freq D (i, u)) + (n - freq D (j, v)) ≤ n := by
  have hA := card_unused hD (x := (i, u)) hik
  have hB := card_unused hD (x := (j, v)) hjk
  have hinter : unused D (i, u) k ∩ unused D (j, v) k = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
    exact ((mem_unused hjk).1 hw2)
      (missing_triangle_free hS hz hzi hzj hzk hij hik hjk huv ((mem_unused hik).1 hw1))
  have hu := card_union_add_card_inter (unused D (i, u) k) (unused D (j, v) k)
  rw [hinter, card_empty, hA, hB] at hu
  have hle : (unused D (i, u) k ∪ unused D (j, v) k).card ≤ n := by
    simpa using card_le_univ (unused D (i, u) k ∪ unused D (j, v) k)
  omega

/-- Frequencies are at most `n` in a linear design. -/
theorem freq_le (hD : Linear D) (x : Label n) : freq D x ≤ n := by
  obtain ⟨g, hg⟩ : ∃ g : Coord, x.1 ≠ g := by
    by_cases h : x.1 = 0
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, h⟩
  rw [← card_neighbors hD hg]
  simpa using card_le_univ (neighbors D x g)

/-- The missing degrees in a coordinate sum to `n^2 - |D|`. -/
theorem sum_missing_add_card (hD : Linear D) (i : Coord) :
    (∑ u : Fin n, (n - freq D (i, u))) + D.card = n * n := by
  rw [← sum_freq D i, ← sum_add_distrib]
  calc _ = ∑ _u : Fin n, n :=
        sum_congr rfl (fun u _ => Nat.sub_add_cancel (freq_le hD (i, u)))
    _ = n * n := by simp

/-- **Degree zero, Cauchy form.**  If some label has frequency zero, then
`n^2 ≤ 2 |D|`. -/
theorem sq_le_two_card_of_freq_zero (hD : Linear D) (hS : Saturated D)
    {z : Label n} (hz : freq D z = 0) : n ^ 2 ≤ 2 * D.card := by
  classical
  obtain ⟨i, j, k, hzi, hzj, hzk, hij, hik, hjk⟩ :
      ∃ i j k : Coord, z.1 ≠ i ∧ z.1 ≠ j ∧ z.1 ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    have h : ∀ c : Coord, ∃ i j k : Coord,
        c ≠ i ∧ c ≠ j ∧ c ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
    exact h z.1
  have hME := sum_missing_add_card hD (D := D) i
  have hMF := sum_missing_add_card hD (D := D) j
  -- The edge sum over the missing pairs between coordinates `i` and `j`.
  have hTle : (∑ u : Fin n, ∑ v ∈ unused D (i, u) j,
      ((n - freq D (i, u)) + (n - freq D (j, v)))) ≤
      (∑ u : Fin n, (n - freq D (i, u))) * n := by
    calc _ ≤ ∑ u : Fin n, ∑ v ∈ unused D (i, u) j, n := by
          apply sum_le_sum; intro u _; apply sum_le_sum; intro v hv
          exact missing_degree_sum_le hD hS hz hzi hzj hzk hij hik hjk
            ((mem_unused hij).1 hv)
      _ = ∑ u : Fin n, (n - freq D (i, u)) * n := by
          apply sum_congr rfl; intro u _
          rw [sum_const, smul_eq_mul, card_unused hD hij]
      _ = _ := by rw [sum_mul]
  have hTe : (∑ u : Fin n, ∑ v ∈ unused D (i, u) j, (n - freq D (i, u))) =
      ∑ u : Fin n, (n - freq D (i, u)) ^ 2 := by
    apply sum_congr rfl; intro u _
    rw [sum_const, smul_eq_mul, card_unused hD hij, sq]
  have hswap : (∑ u : Fin n, ∑ v ∈ unused D (i, u) j, (n - freq D (j, v))) =
      ∑ v : Fin n, ∑ u ∈ unused D (j, v) i, (n - freq D (j, v)) := by
    apply sum_comm'
    intro u v
    simp only [mem_univ, true_and, and_true]
    rw [mem_unused hij, mem_unused (Ne.symm hij)]
    exact ⟨fun h hu => h (used_symm hu), fun h hu => h (used_symm hu)⟩
  have hTf : (∑ u : Fin n, ∑ v ∈ unused D (i, u) j, (n - freq D (j, v))) =
      ∑ v : Fin n, (n - freq D (j, v)) ^ 2 := by
    rw [hswap]
    apply sum_congr rfl; intro v _
    rw [sum_const, smul_eq_mul, card_unused hD (Ne.symm hij), sq]
  have hTsum : (∑ u : Fin n, ∑ v ∈ unused D (i, u) j,
      ((n - freq D (i, u)) + (n - freq D (j, v)))) =
      (∑ u : Fin n, (n - freq D (i, u)) ^ 2) + ∑ v : Fin n, (n - freq D (j, v)) ^ 2 := by
    rw [← hTe, ← hTf, ← sum_add_distrib]
    apply sum_congr rfl; intro u _
    rw [sum_add_distrib]
  -- Cauchy on both sides.
  have hcE := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n)))
    (f := fun u => n - freq D (i, u))
  have hcF := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n)))
    (f := fun v => n - freq D (j, v))
  simp only [card_univ, Fintype.card_fin] at hcE hcF
  generalize (∑ u : Fin n, ∑ v ∈ unused D (i, u) j,
      ((n - freq D (i, u)) + (n - freq D (j, v)))) = T at hTle hTsum
  generalize (∑ u : Fin n, (n - freq D (i, u)) ^ 2) = X at hTsum hcE
  generalize (∑ v : Fin n, (n - freq D (j, v)) ^ 2) = Y at hTsum hcF
  generalize (∑ u : Fin n, (n - freq D (i, u))) = M at hME hTle hcE
  generalize (∑ v : Fin n, (n - freq D (j, v))) = M' at hMF hcF
  have hMM : M' = M := by omega
  subst hMM
  have key : (2 * M') * M' ≤ (n * n) * M' := by
    calc (2 * M') * M' = M' ^ 2 + M' ^ 2 := by ring
      _ ≤ n * X + n * Y := add_le_add hcE hcF
      _ = n * T := by rw [hTsum]; ring
      _ ≤ n * (M' * n) := Nat.mul_le_mul_left _ hTle
      _ = (n * n) * M' := by ring
  rw [sq]
  rcases Nat.eq_zero_or_pos M' with h0 | hpos
  · omega
  · have := Nat.le_of_mul_le_mul_right key hpos
    omega

/-- For order six: a frequency-zero label forces at least 18 words. -/
theorem eighteen_le_card_of_freq_zero {D : Design 6} (hD : Linear D)
    (hS : Saturated D) {z : Label 6} (hz : freq D z = 0) : 18 ≤ D.card := by
  have h := sq_le_two_card_of_freq_zero hD hS hz
  norm_num at h
  omega

/-- **Degree zero at size 17.**  No linear saturated order-six design of
size 17 has a label of frequency zero. -/
theorem seventeen_no_freq_zero {D : Design 6} (hD : Linear D) (hS : Saturated D)
    (hc : D.card = 17) (z : Label 6) : freq D z ≠ 0 := by
  intro hz
  have h := eighteen_le_card_of_freq_zero hD hS hz
  omega

end LatinGap.Structure17
