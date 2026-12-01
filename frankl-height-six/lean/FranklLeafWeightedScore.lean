import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Leaf-weighted score bookkeeping for one-source Frankl configurations

Kernel-checked pieces of `twelve-omissions.md` and `fourteen-omissions.md`
(seven isolates, one forcing source):

* `two_mul_sum_card_inter_le`: if every point of `S` lies in at most half of
  the members of `F`, then `2 * Σ_X |X ∩ S| ≤ |S| * |F|`.
* `leaf_weighted_score`: the inequality (★)
  `Σ_X (|X ∩ I| - (|I|-1)/2 - |Λ \ X| / |Λ|) ≤ 0`.
* `height_two_slice`: a union-closed family of height at most two with
  maximum `W` has at most `|W| + 1` members and
  `Σ_X |Λ \ X| ≤ |G| * (|Λ| - |W|) + |W|`.
* `slice_bounds`: the five closed-form slice maxima used in the notes.
* `budget_twelve_final`, `budget_fourteen_final`, `deep_height_three_final`:
  the final arithmetic of the two notes.

The closure minima, the exceptional-pair maxima and the assembly of the
per-trace bounds are not formalized here.
-/

namespace FranklLeafWeighted

open Finset

section Counting

variable {α : Type*} [DecidableEq α]

/-- Double counting of incidences between members and points of `S`. -/
theorem sum_card_inter_eq (F : Finset (Finset α)) (S : Finset α) :
    ∑ X ∈ F, (X ∩ S).card = ∑ x ∈ S, (F.filter (fun X => x ∈ X)).card := by
  have h1 : ∀ X : Finset α, (X ∩ S).card = ∑ x ∈ S, if x ∈ X then 1 else 0 := by
    intro X
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  simp_rw [h1, Finset.card_filter]
  exact Finset.sum_comm

/-- If each point of `S` is in at most half of the members of `F`, the total
size of the traces on `S` is at most `|S| |F| / 2`. -/
theorem two_mul_sum_card_inter_le (F : Finset (Finset α)) (S : Finset α)
    (hfreq : ∀ x ∈ S, 2 * (F.filter (fun X => x ∈ X)).card ≤ F.card) :
    2 * ∑ X ∈ F, (X ∩ S).card ≤ S.card * F.card := by
  rw [sum_card_inter_eq, Finset.mul_sum]
  calc ∑ x ∈ S, 2 * (F.filter (fun X => x ∈ X)).card
      ≤ ∑ _x ∈ S, F.card := Finset.sum_le_sum hfreq
    _ = S.card * F.card := by rw [Finset.sum_const, smul_eq_mul]

/-- The leaf-weighted inequality (★): isolates with weight one and leaves with
weight `1/|Λ|`.  For `|I| = 7` the constant is `3`. -/
theorem leaf_weighted_score (F : Finset (Finset α)) (I Λ : Finset α)
    (hI : ∀ x ∈ I, 2 * (F.filter (fun X => x ∈ X)).card ≤ F.card)
    (hΛ : ∀ x ∈ Λ, 2 * (F.filter (fun X => x ∈ X)).card ≤ F.card)
    (hL : 0 < Λ.card) :
    ∑ X ∈ F, (((X ∩ I).card : ℚ) - ((I.card : ℚ) - 1) / 2
        - ((Λ \ X).card : ℚ) / Λ.card) ≤ 0 := by
  have hLq : (0 : ℚ) < Λ.card := by exact_mod_cast hL
  have key : ∀ X : Finset α, ((Λ \ X).card : ℚ) = Λ.card - (X ∩ Λ).card := by
    intro X
    have h := Finset.card_sdiff_add_card_inter Λ X
    rw [Finset.inter_comm] at h
    have h' : ((Λ \ X).card : ℚ) + (X ∩ Λ).card = Λ.card := by exact_mod_cast h
    linarith
  have hI' : 2 * (∑ X ∈ F, ((X ∩ I).card : ℚ)) ≤ (I.card : ℚ) * F.card := by
    exact_mod_cast two_mul_sum_card_inter_le F I hI
  have hΛ' : 2 * (∑ X ∈ F, ((X ∩ Λ).card : ℚ)) ≤ (Λ.card : ℚ) * F.card := by
    exact_mod_cast two_mul_sum_card_inter_le F Λ hΛ
  have hrw : ∑ X ∈ F, (((X ∩ I).card : ℚ) - ((I.card : ℚ) - 1) / 2
        - ((Λ \ X).card : ℚ) / Λ.card)
      = ∑ X ∈ F, ((X ∩ I).card : ℚ) + (∑ X ∈ F, ((X ∩ Λ).card : ℚ)) / Λ.card
        - (F.card : ℚ) * (((I.card : ℚ) - 1) / 2 + 1) := by
    simp_rw [key]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.sum_div, nsmul_eq_mul]
    have : ∑ X ∈ F, ((Λ.card : ℚ) - (X ∩ Λ).card) / Λ.card
        = ∑ X ∈ F, (1 - ((X ∩ Λ).card : ℚ) / Λ.card) := by
      refine Finset.sum_congr rfl (fun X _ => ?_)
      field_simp
    rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hrw]
  have hdiv : (∑ X ∈ F, ((X ∩ Λ).card : ℚ)) / Λ.card ≤ (F.card : ℚ) / 2 := by
    rw [div_le_div_iff₀ hLq (by norm_num)]
    linarith
  nlinarith

end Counting

section Slice

variable {β : Type*} [DecidableEq β]

/-- Structure of a union-closed family of height at most two with maximum `W`. -/
theorem height_two_slice (G : Finset (Finset β)) (Λ W : Finset β)
    (hsub : ∀ X ∈ G, X ⊆ Λ)
    (hU : ∀ X ∈ G, ∀ Y ∈ G, X ∪ Y ∈ G)
    (hH : ∀ X ∈ G, ∀ Y ∈ G, ∀ Z ∈ G, X ⊂ Y → Y ⊂ Z → False)
    (hW : W ∈ G) (hWmax : ∀ X ∈ G, X ⊆ W) :
    G.card ≤ W.card + 1 ∧
      ∑ X ∈ G, (Λ \ X).card ≤ G.card * (Λ.card - W.card) + W.card := by
  classical
  set G' := G.erase W with hG'
  -- complements in `W` of distinct proper members are disjoint
  have hdisj : (G' : Set (Finset β)).PairwiseDisjoint (fun X => W \ X) := by
    intro X hX Y hY hXY
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_singleton_iff, hG'] at hX hY
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzX hzY
    rw [Finset.mem_sdiff] at hzX hzY
    have hXYG := hU X hX.1 Y hY.1
    have hsubW := hWmax _ hXYG
    have hne : X ∪ Y ≠ W := by
      intro h
      have : z ∈ X ∪ Y := h ▸ hzX.1
      rcases Finset.mem_union.mp this with h1 | h1
      · exact hzX.2 h1
      · exact hzY.2 h1
    have hXW : X ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hWmax X hX.1, hX.2⟩
    by_cases hYX : Y ⊆ X
    · have hYX' : Y ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨hYX, fun h => hXY h.symm⟩
      exact hH Y hY.1 X hX.1 W hW hYX' hXW
    · have h1 : X ⊂ X ∪ Y := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
        intro h
        apply hYX
        rw [h]
        exact Finset.subset_union_right
      have h2 : X ∪ Y ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hsubW, hne⟩
      exact hH X hX.1 (X ∪ Y) hXYG W hW h1 h2
  have hsum : ∑ X ∈ G', (W \ X).card ≤ W.card := by
    rw [← Finset.card_biUnion hdisj]
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨X, _, hzX⟩ := hz
    exact (Finset.mem_sdiff.mp hzX).1
  have hpos : ∀ X ∈ G', 1 ≤ (W \ X).card := by
    intro X hX
    rw [hG', Finset.mem_erase] at hX
    have hXW : X ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hWmax X hX.2, hX.1⟩
    obtain ⟨z, hzW, hzX⟩ := Finset.exists_of_ssubset hXW
    exact Finset.card_pos.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hzW, hzX⟩⟩
  have hcardG' : G'.card ≤ W.card := by
    calc G'.card = ∑ _X ∈ G', 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ X ∈ G', (W \ X).card := Finset.sum_le_sum hpos
      _ ≤ W.card := hsum
  have hcardG : G.card = G'.card + 1 := (Finset.card_erase_add_one hW).symm
  refine ⟨by omega, ?_⟩
  have hWΛ : W ⊆ Λ := hsub W hW
  have hsplit : ∀ X ∈ G, (Λ \ X).card = (Λ.card - W.card) + (W \ X).card := by
    intro X hX
    have hXW := hWmax X hX
    have e1 : Λ \ X = (Λ \ W) ∪ (W \ X) := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hzΛ, hzX⟩
        by_cases hzW : z ∈ W
        · exact Or.inr ⟨hzW, hzX⟩
        · exact Or.inl ⟨hzΛ, hzW⟩
      · rintro (⟨hzΛ, hzW⟩ | ⟨hzW, hzX⟩)
        · exact ⟨hzΛ, fun h => hzW (hXW h)⟩
        · exact ⟨hWΛ hzW, hzX⟩
    have e2 : Disjoint (Λ \ W) (W \ X) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_sdiff.mp hz2).1
    rw [e1, Finset.card_union_of_disjoint e2, Finset.card_sdiff_of_subset hWΛ]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hWW : W \ W = ∅ := Finset.sdiff_self W
  have : ∑ X ∈ G, (W \ X).card = ∑ X ∈ G', (W \ X).card := by
    rw [hG', ← Finset.sum_erase_add G _ hW, hWW, Finset.card_empty, add_zero]
  rw [this]
  omega

/-- The five closed-form slice maxima, in terms of `b = |G|`, `k = |W|`,
`S = Σ |Λ \ X|` and `L = |Λ|`. -/
theorem slice_bounds (b k L S : ℚ) (hb1 : 1 ≤ b) (hbk : b ≤ k + 1) (_hk : 0 ≤ k)
    (hkL : k ≤ L) (hS : S ≤ b * (L - k) + k) (hL : 0 < L) :
    S / L ≤ L / 4 + 1 ∧ b + S / L ≤ L + 2 ∧ b + 2 * S / L ≤ 9 * L / 8 + 3 ∧
      2 * S / L - b ≤ L / 8 + 1 ∧ 3 * b + 2 * S / L ≤ 3 * L + 5 := by
  have hS' : S ≤ (k + 1) * (L - k) + k := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hL]; nlinarith [sq_nonneg (2 * k - L)]
  · have : S / L ≤ k + 1 - k ^ 2 / L := by
      rw [div_le_iff₀ hL]
      have : (k + 1 - k ^ 2 / L) * L = k * L + L - k ^ 2 := by field_simp
      nlinarith
    have h2 : k + 1 - k ^ 2 / L ≤ L - k + 1 := by
      have : k ^ 2 / L ≥ 2 * k - L := by
        rw [ge_iff_le, le_div_iff₀ hL]; nlinarith [sq_nonneg (L - k)]
      linarith
    linarith
  · have : 2 * S / L ≤ 2 * (k + 1) - 2 * k ^ 2 / L := by
      rw [div_le_iff₀ hL]
      have : (2 * (k + 1) - 2 * k ^ 2 / L) * L = 2 * k * L + 2 * L - 2 * k ^ 2 := by
        field_simp
      nlinarith
    have h2 : 3 * k - 2 * k ^ 2 / L ≤ 9 * L / 8 := by
      have : 2 * k ^ 2 / L ≥ 3 * k - 9 * L / 8 := by
        rw [ge_iff_le, le_div_iff₀ hL]; nlinarith [sq_nonneg (4 * k - 3 * L)]
      linarith
    linarith
  · by_cases hcase : 2 * k ≤ L
    · have hS2 : 2 * S ≤ 2 * (b * (L - k) + k) := by linarith
      have : 2 * S / L - b ≤ (b * (L - 2 * k) + 2 * k) / L := by
        rw [sub_le_iff_le_add, div_add' _ _ _ hL.ne', div_le_div_iff_of_pos_right hL]
        nlinarith
      have h3 : (b * (L - 2 * k) + 2 * k) / L ≤ L / 8 + 1 := by
        rw [div_le_iff₀ hL]
        nlinarith [sq_nonneg (L - 4 * k), mul_le_mul_of_nonneg_right hbk
          (by linarith : (0:ℚ) ≤ L - 2 * k)]
      linarith
    · have : 2 * S / L - b ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hL]
        nlinarith
      have : (0 : ℚ) ≤ L / 8 := by positivity
      linarith
  · have : 2 * S / L ≤ 2 * (k + 1) - 2 * k ^ 2 / L := by
      rw [div_le_iff₀ hL]
      have : (2 * (k + 1) - 2 * k ^ 2 / L) * L = 2 * k * L + 2 * L - 2 * k ^ 2 := by
        field_simp
      nlinarith
    have h2 : 5 * k - 2 * k ^ 2 / L ≤ 3 * L := by
      have : 2 * k ^ 2 / L ≥ 5 * k - 3 * L := by
        rw [ge_iff_le, le_div_iff₀ hL]
        nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ 3 * L - 2 * k) (by linarith : (0:ℚ) ≤ L - k)]
      linarith
    linarith

end Slice

section Final

/-- Final inequality of `twelve-omissions.md` (budget at most twelve). -/
theorem budget_twelve_final (L a f d n Eo r : ℚ) (hL : 5 ≤ L) (ha : 0 ≤ a)
    (hf : f = 0 ∨ (f = 1 ∧ 4 ≤ a)) (hd : d ≤ 12 - a - f) (hr : 0 ≤ r)
    (hn : 5 * r ≤ n) (_hEo : 0 ≤ Eo) (hE : Eo + r ≤ 7) :
    0 < 3 + 4 * L - a - 2 * f + n - (d - n) * L / 4 - Eo - r * L := by
  have hdL : d * L ≤ (12 - a - f) * L := mul_le_mul_of_nonneg_right hd (by linarith)
  have hnL : 5 * r * L ≤ n * L := mul_le_mul_of_nonneg_right hn (by linarith)
  rcases hf with hf | ⟨hf, ha4⟩ <;> subst hf <;> nlinarith [mul_nonneg ha (by linarith : (0:ℚ) ≤ L - 5),
    mul_nonneg hr (by linarith : (0:ℚ) ≤ L - 5)]

/-- Final inequality of `fourteen-omissions.md` without a deep triple.  The
exceptional-pair maxima `E ≤ 4` (any `d ≤ 14`) and `E ≤ 3` (`d ≤ 13`) are the
computed values `E_max(14) = 4`, `E_max(13) = 3`. -/
theorem budget_fourteen_final (L a f d n Eo r : ℚ) (hL : 5 ≤ L) (ha : 0 ≤ a)
    (hf : f = 0 ∨ (f = 1 ∧ 4 ≤ a)) (hd : d ≤ 14 - a - f) (hr : 0 ≤ r)
    (hn : 5 * r ≤ n) (_hEo : 0 ≤ Eo) (hE : Eo + r ≤ 4)
    (hE13 : 1 ≤ a + f → Eo + r ≤ 3) :
    0 < 3 + 4 * L - a - 2 * f + n - (d - n) * L / 4 - Eo - r * L := by
  have hdL : d * L ≤ (14 - a - f) * L := mul_le_mul_of_nonneg_right hd (by linarith)
  have hnL : 5 * r * L ≤ n * L := mul_le_mul_of_nonneg_right hn (by linarith)
  rcases hf with hf | ⟨hf, ha4⟩ <;> subst hf
  · by_cases ha1 : 1 ≤ a
    · have := hE13 (by linarith)
      nlinarith [mul_nonneg ha (by linarith : (0:ℚ) ≤ L - 5),
        mul_nonneg hr (by linarith : (0:ℚ) ≤ L - 5)]
    · nlinarith [mul_nonneg ha (by linarith : (0:ℚ) ≤ L - 5),
        mul_nonneg hr (by linarith : (0:ℚ) ≤ L - 5)]
  · have := hE13 (by linarith)
    nlinarith [mul_nonneg ha (by linarith : (0:ℚ) ≤ L - 5),
      mul_nonneg hr (by linarith : (0:ℚ) ≤ L - 5)]

/-- Deep triple whose slice has height at most two (`a = 4`, `f = 0`,
`d ≤ 10`, `E ≤ E_max(10) = 2`, `n ≥ 4r`). -/
theorem deep_height_two_final (L d n Eo r : ℚ) (hL : 5 ≤ L) (hd : d ≤ 10)
    (hr : 0 ≤ r) (hn : 4 * r ≤ n) (_hEo : 0 ≤ Eo) (hE : Eo + r ≤ 2) :
    0 < 3 + 4 * L - 4 + n - (d - n) * L / 4 - Eo - r * L := by
  have hdL : d * L ≤ 10 * L := mul_le_mul_of_nonneg_right hd (by linarith)
  have hnL : 4 * r * L ≤ n * L := mul_le_mul_of_nonneg_right hn (by linarith)
  nlinarith [mul_nonneg hr (by linarith : (0:ℚ) ≤ L - 5)]

/-- Deep triple whose slice has height three: the weighted sum of the note,
with `pside ≥ 96` and `e ≤ 2` exceptional missing pairs inside the triple;
`j = 1` if the extra omission is a repeated `J`-triple (then `pside ≥ 100`,
and the four `J`-triples cost `17 + 3L` instead of `20`); `0 ≤ j ≤ 1`
interpolates linearly. -/
theorem deep_height_three_final (L pside e j : ℚ) (hL : 5 ≤ L) (_he0 : 0 ≤ e)
    (he : e ≤ 2) (hj0 : 0 ≤ j) (hj : j ≤ 1) (hp : 96 + 4 * j ≤ pside) :
    0 < pside + (11 * L + 9) - 6 - e * (9 * L / 8) - 8
      - (20 + j * (3 * L - 3)) - (9 * L / 8 + 3) - 12 * (L / 8 + 1) := by
  nlinarith [mul_le_mul_of_nonneg_left he (by linarith : (0:ℚ) ≤ L),
    mul_le_mul_of_nonneg_left hj (by linarith : (0:ℚ) ≤ L)]

end Final

end FranklLeafWeighted

#print axioms FranklLeafWeighted.leaf_weighted_score
#print axioms FranklLeafWeighted.height_two_slice
#print axioms FranklLeafWeighted.slice_bounds
#print axioms FranklLeafWeighted.budget_twelve_final
#print axioms FranklLeafWeighted.budget_fourteen_final
#print axioms FranklLeafWeighted.deep_height_two_final
#print axioms FranklLeafWeighted.deep_height_three_final
