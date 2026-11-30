import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Antichain bookkeeping for the budget-sixteen exclusion

Kernel-checked pieces of `sixteen-omissions.md` (seven isolates, one forcing
source, at most sixteen larger omissions):

* `chain_free_of_five_above`: (H) for the low traces of `A₁`.  A member of
  the avoiding family with five strictly larger members above it in the whole
  family has no member strictly below it, when the family has no seven-chain.
* `low_traces_antichain`: the low avoiding traces with no strict pair below
  form an antichain (union closure plus traces `X ∩ I`).
* `low_antichain_card`: on seven isolates, an antichain of traces of rank at
  most three with `n₃` triples has at most `21 + 2 n₃ / 5` members (LYM).
* `ordinary_final`, `deep_height_two_final`, `deep_height_three_final`,
  `present_deep_final`, `star_final`, `star_repeated_final`: the final
  arithmetic of the note, including the slice maximum `M_L(2,1) ≤ 2L+3`.

The closure minima and the exceptional-pair maxima `E_max(d)` remain computed
(two independent programs), not kernel-checked.
-/

namespace FranklSixteen

open Finset

section Antichain

variable {β : Type*} [DecidableEq β]

omit [DecidableEq β] in
/-- (H) in the form used for `A₁`: if `X` has five strictly increasing members
of `F` above it and `F` has no strict seven-chain, nothing in `F` lies strictly
below `X`. -/
theorem chain_free_of_five_above (F : Finset (Finset β))
    (hno7 : ∀ x₁ ∈ F, ∀ x₂ ∈ F, ∀ x₃ ∈ F, ∀ x₄ ∈ F, ∀ x₅ ∈ F, ∀ x₆ ∈ F, ∀ x₇ ∈ F,
      x₁ ⊂ x₂ → x₂ ⊂ x₃ → x₃ ⊂ x₄ → x₄ ⊂ x₅ → x₅ ⊂ x₆ → x₆ ⊂ x₇ → False)
    (X : Finset β) (hX : X ∈ F) (c₁ c₂ c₃ c₄ c₅ : Finset β)
    (h₁ : c₁ ∈ F) (h₂ : c₂ ∈ F) (h₃ : c₃ ∈ F) (h₄ : c₄ ∈ F) (h₅ : c₅ ∈ F)
    (s₀ : X ⊂ c₁) (s₁ : c₁ ⊂ c₂) (s₂ : c₂ ⊂ c₃) (s₃ : c₃ ⊂ c₄) (s₄ : c₄ ⊂ c₅) :
    ∀ Y ∈ F, ¬ Y ⊂ X := fun Y hY hYX =>
  hno7 Y hY X hX c₁ h₁ c₂ h₂ c₃ h₃ c₄ h₄ c₅ h₅ hYX s₀ s₁ s₂ s₃ s₄

/-- The traces `T` of avoiding members such that no avoiding member lies strictly
below a member of trace `T` form an antichain. -/
theorem low_traces_antichain (B : Finset (Finset β)) (I : Finset β)
    (hU : ∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) (A : Set (Finset β))
    (hA : ∀ T ∈ A, ∃ X ∈ B, X ∩ I = T)
    (hno : ∀ T ∈ A, ∀ X ∈ B, X ∩ I = T → ∀ Y ∈ B, ¬ Y ⊂ X) :
    IsAntichain (· ⊆ ·) A := by
  intro T' hT' T hT hne hsub
  obtain ⟨Y, hY, hYT⟩ := hA T' hT'
  obtain ⟨X, hX, hXT⟩ := hA T hT
  have hXY := hU X hX Y hY
  have htr : (X ∪ Y) ∩ I = T := by
    rw [Finset.union_inter_distrib_right, hXT, hYT, Finset.union_eq_left.mpr hsub]
  refine hno T hT (X ∪ Y) hXY htr Y hY ?_
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, ?_⟩
  intro h
  apply hne
  rw [← hYT, ← htr, ← h]

/-- LYM on seven points for antichains of rank at most three:
`5 |𝒜| ≤ 105 + 2 n₃`, i.e. `|𝒜| ≤ 21 + 2 n₃ / 5`. -/
theorem low_antichain_card (𝒜 : Finset (Finset (Fin 7)))
    (h𝒜 : IsAntichain (· ⊆ ·) (SetLike.coe 𝒜)) (hsmall : ∀ s ∈ 𝒜, s.card ≤ 3) :
    5 * 𝒜.card ≤ 105 + 2 * (𝒜.filter (fun s => s.card = 3)).card := by
  have hLYM := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) h𝒜
  rw [Fintype.card_fin] at hLYM
  have hpt : ∀ s ∈ 𝒜, (if s.card = 3 then (1 / 35 : ℚ) else 1 / 21)
      ≤ ((Nat.choose 7 s.card : ℕ) : ℚ)⁻¹ := by
    intro s hs
    have h3 := hsmall s hs
    have : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> norm_num [Nat.choose]
  have hsum := (Finset.sum_le_sum hpt).trans hLYM
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hc := Finset.card_filter_add_card_filter_not (s := 𝒜) (fun s => s.card = 3)
  have hc' : ((𝒜.filter (fun s => s.card = 3)).card : ℚ)
      + ((𝒜.filter (fun s => ¬ s.card = 3)).card : ℚ) = 𝒜.card := by exact_mod_cast hc
  have : (5 * 𝒜.card : ℚ) ≤ 105 + 2 * ((𝒜.filter (fun s => s.card = 3)).card : ℚ) := by
    linarith
  exact_mod_cast this

end Antichain

section Final

/-- Bound (A) in the ordinary configurations: `d + a + f ≤ 16`, `f ≤ 1`,
`E ≤ E_max(16) = 6`, `t ≤ d - 5r`. -/
theorem ordinary_final (L a f d E t r : ℚ) (hL : 5 ≤ L) (_ha : 0 ≤ a) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) (hd : 0 ≤ d) (hm : a + f + d ≤ 16) (hE : E ≤ 6) (hr : 0 ≤ r)
    (ht : t ≤ d - 5 * r) :
    0 < 32 + 4 * L - a - 2 * f - 3 / 5 * d - E - t * L / 4 - r * L := by
  have h1 : t * L ≤ (d - 5 * r) * L := mul_le_mul_of_nonneg_right ht (by linarith)
  have h2 : 0 ≤ (16 - d) * L := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ r * L := mul_nonneg hr (by linarith)
  nlinarith

/-- Missing deep triple, slice height at most two: `a ≥ 4`, `f = 0`,
`a + d ≤ 16`, `d ≤ 12`, `E ≤ E_max(12) = 3`, `t ≤ d - 4r`. -/
theorem deep_height_two_final (L a d E t r : ℚ) (hL : 5 ≤ L) (_ha : 4 ≤ a)
    (hd : 0 ≤ d) (hd12 : d ≤ 12) (hm : a + d ≤ 16) (hE : E ≤ 3) (_hr : 0 ≤ r)
    (ht : t ≤ d - 4 * r) :
    0 < 32 + 4 * L - a - 3 / 5 * d - E - t * L / 4 - r * L := by
  have h1 : t * L ≤ (d - 4 * r) * L := mul_le_mul_of_nonneg_right ht (by linarith)
  have h2 : 0 ≤ (12 - d) * L := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Missing deep triple, slice height three: the weighted sum with
`P`-side at least `92` (at least `98` when a `J`-triple is repeated, `j = 1`),
`e ≤ 2` exceptional missing pairs inside the triple. -/
theorem deep_height_three_final (L pside e j : ℚ) (hL : 5 ≤ L) (_he0 : 0 ≤ e)
    (he : e ≤ 2) (hj0 : 0 ≤ j) (hj : j ≤ 1) (hp : 92 + 6 * j ≤ pside) :
    0 < pside - 40 + L * (11 - 9 / 8 * e - 9 / 8 - 3 / 2 - 3 * j) := by
  nlinarith [mul_le_mul_of_nonneg_left he (by linarith : (0:ℚ) ≤ L),
    mul_le_mul_of_nonneg_left hj (by linarith : (0:ℚ) ≤ L)]

/-- Present deep triple: `n₃ ≤ 22` gives `|A₁| ≤ 35 - 2·13/5`; six pair
corrections, thirteen low missing-or-deep triples, `t ≤ 13 - 5r`. -/
theorem present_deep_final (L t r : ℚ) (hL : 5 ≤ L) (hr : 0 ≤ r) (ht : t ≤ 13 - 5 * r) :
    0 < 67 + 4 * L - 4 - (35 - 2 / 5 * 13) - 6 - 13 - t * L / 4 - r * L := by
  have h1 : t * L ≤ (13 - 5 * r) * L := mul_le_mul_of_nonneg_right ht (by linarith)
  nlinarith [mul_nonneg hr (by linarith : (0:ℚ) ≤ L)]

/-- Star whose centre is not repeated: bound (A) with `E = 6`, an extra `-2`
for the centre, `a + d ≤ 16`, `d ≤ 16`, `t ≤ d - 5r`. -/
theorem star_final (L a d t r : ℚ) (hL : 5 ≤ L) (_ha : 0 ≤ a) (hd : d ≤ 16)
    (hm : a + d ≤ 16) (hr : 0 ≤ r) (ht : t ≤ d - 5 * r) :
    0 < 32 + 4 * L - a - 3 / 5 * d - 6 - 2 - t * L / 4 - r * L := by
  have h1 : t * L ≤ (d - 5 * r) * L := mul_le_mul_of_nonneg_right ht (by linarith)
  have h2 : 0 ≤ (16 - d) * L := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hr (by linarith : (0:ℚ) ≤ L)]

/-- The slice maximum `M_L(2,1)`: a height-two slice with `b ≤ k + 1` members
and `S ≤ b (L - k) + k` missing leaves has `2b + S/L ≤ 2L + 3`. -/
theorem slice_two_one (b k L S : ℚ) (_hb1 : 1 ≤ b) (hbk : b ≤ k + 1) (_hk : 0 ≤ k)
    (hkL : k ≤ L) (hS : S ≤ b * (L - k) + k) (hL : 0 < L) :
    2 * b + S / L ≤ 2 * L + 3 := by
  rw [← sub_nonneg]
  have : 2 * L + 3 - (2 * b + S / L) = ((2 * L + 3 - 2 * b) * L - S) / L := by
    field_simp
    ring
  rw [this]
  apply div_nonneg _ hL.le
  nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ k + 1 - b) (by linarith : (0:ℚ) ≤ 3 * L - k),
    mul_nonneg (by linarith : (0:ℚ) ≤ L - k) (by linarith : (0:ℚ) ≤ 2 * L - k)]

/-- Star whose centre is repeated: only `∅`, the centre and at most one triple
are low, so `Ψ ≥ 67 + 4L - 1 - 1 - (2L + 1) - 1`. -/
theorem star_repeated_final (L : ℚ) (hL : 5 ≤ L) :
    0 < 67 + 4 * L - 1 - 1 - (2 * L + 1) - 1 := by linarith

end Final

end FranklSixteen

#print axioms FranklSixteen.chain_free_of_five_above
#print axioms FranklSixteen.low_traces_antichain
#print axioms FranklSixteen.low_antichain_card
#print axioms FranklSixteen.ordinary_final
#print axioms FranklSixteen.deep_height_two_final
#print axioms FranklSixteen.deep_height_three_final
#print axioms FranklSixteen.present_deep_final
#print axioms FranklSixteen.star_final
#print axioms FranklSixteen.slice_two_one
#print axioms FranklSixteen.star_repeated_final
