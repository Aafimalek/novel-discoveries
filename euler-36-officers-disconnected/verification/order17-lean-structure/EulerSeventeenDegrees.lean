import EulerDegreeZeroCauchy

/-!
# Size 17: minimum-degree dichotomy and elementary degree facts

For a linear saturated order-six design with 17 words:

* every label has frequency at least one (degree zero, via Cauchy);
* every coordinate group has a label of frequency at most two, so a
  minimum frequency of three or more is impossible;
* hence either some label has frequency one (the degree-one family), or
  the minimum frequency is exactly two and *every* group contains a label
  of frequency two (the degree-two family);
* in the degree-one family, two frequency-one labels in different groups
  always co-occur (otherwise a 4×4 candidate rectangle forces 18 words),
  a group contains at most one frequency-one label as soon as another group
  contains one, and all such labels lie in one common word;
* in the degree-two family, each group has excess `∑ (f - 2) = 5`, and
  either it has at most two labels of frequency two (then at least four of
  frequency at least three) or at least three of frequency two.
-/

namespace LatinGap.Structure17
open Finset
open scoped BigOperators

/-- Lower bound for a group sum: labels of a subset `S` have frequency at
least `t`, all others at least `m`. -/
theorem group_sum_lower {n : ℕ} {D : Design n} (i : Coord) (S : Finset (Fin n))
    {t m : ℕ} (hS : ∀ c ∈ S, t ≤ freq D (i, c)) (hm : ∀ c, m ≤ freq D (i, c)) :
    t * S.card + m * (n - S.card) ≤ D.card := by
  have total := sum_sdiff (f := fun c : Fin n => freq D (i, c)) (subset_univ S)
  change (∑ c ∈ univ \ S, freq D (i, c)) + (∑ c ∈ S, freq D (i, c)) =
    ∑ c : Fin n, freq D (i, c) at total
  rw [sum_freq] at total
  have h1 : t * S.card ≤ ∑ c ∈ S, freq D (i, c) :=
    calc t * S.card = ∑ _c ∈ S, t := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hS
  have h2 : m * (n - S.card) ≤ ∑ c ∈ univ \ S, freq D (i, c) :=
    calc m * (n - S.card) = ∑ _c ∈ univ \ S, m := by
          rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ S), card_univ,
            Fintype.card_fin, mul_comm]
      _ ≤ _ := sum_le_sum (fun c _ => hm c)
  omega

section Seventeen

variable {D : Design 6}

/-- Degree zero is impossible at size 17. -/
theorem seventeen_freq_pos (hD : Linear D) (hS : Saturated D) (hc : D.card = 17)
    (x : Label 6) : 1 ≤ freq D x :=
  Nat.one_le_iff_ne_zero.mpr (seventeen_no_freq_zero hD hS hc x)

/-- Every group of a size-17 design has a label of frequency at most two
(only the size is used). -/
theorem seventeen_exists_le_two (hc : D.card = 17) (i : Coord) :
    ∃ a : Fin 6, freq D (i, a) ≤ 2 := by
  by_contra! h
  have := group_sum_lower (D := D) i univ (t := 3) (m := 3)
    (fun c _ => by have := h c; omega) (fun c => by have := h c; omega)
  rw [card_univ, Fintype.card_fin] at this
  omega

/-- Higher minimum degree is impossible at size 17. -/
theorem seventeen_not_min_three (hc : D.card = 17) :
    ¬ ∀ x : Label 6, 3 ≤ freq D x := by
  intro h
  obtain ⟨a, ha⟩ := seventeen_exists_le_two hc 0
  have := h (0, a)
  omega

/-- With minimum frequency two at size 17, every group contains a label of
frequency exactly two. -/
theorem mintwo_low_in_every_group (hc : D.card = 17)
    (hm : ∀ x : Label 6, 2 ≤ freq D x) (i : Coord) :
    ∃ a : Fin 6, freq D (i, a) = 2 := by
  obtain ⟨a, ha⟩ := seventeen_exists_le_two hc i
  exact ⟨a, le_antisymm ha (hm (i, a))⟩

/-- **The degree dichotomy at size 17.**  Either some label has frequency
one (and none has frequency zero), or the minimum frequency is exactly two
and every group contains a label of frequency two. -/
theorem seventeen_degree_dichotomy (hD : Linear D) (hS : Saturated D)
    (hc : D.card = 17) :
    ((∀ x : Label 6, 1 ≤ freq D x) ∧ ∃ x : Label 6, freq D x = 1) ∨
    ((∀ x : Label 6, 2 ≤ freq D x) ∧ ∀ i : Coord, ∃ a : Fin 6, freq D (i, a) = 2) := by
  by_cases h : ∃ x : Label 6, freq D x = 1
  · exact Or.inl ⟨seventeen_freq_pos hD hS hc, h⟩
  · push Not at h
    have hm : ∀ x : Label 6, 2 ≤ freq D x := fun x => by
      have h1 := seventeen_freq_pos hD hS hc x
      have h2 := h x
      omega
    exact Or.inr ⟨hm, mintwo_low_in_every_group hc hm⟩

/-! ### Degree one -/

/-- Two frequency-one labels in different groups of a size-17 design
co-occur: an unused such pair would force a used 4×4 candidate rectangle,
so four labels of one group would have frequency at least four. -/
theorem seventeen_leaves_used (hD : Linear D) (hS : Saturated D) (hc : D.card = 17)
    {x y : Label 6} (hxy : x.1 ≠ y.1) (hx : freq D x = 1) (hy : freq D y = 1) :
    Used D x y := by
  by_contra hU
  obtain ⟨k, l, hxk, hxl, hyk, hyl, hkl⟩ : ∃ k l : Coord,
      x.1 ≠ k ∧ x.1 ≠ l ∧ y.1 ≠ k ∧ y.1 ≠ l ∧ k ≠ l := by
    have h : ∀ a b : Coord, a ≠ b → ∃ k l : Coord,
        a ≠ k ∧ a ≠ l ∧ b ≠ k ∧ b ≠ l ∧ k ≠ l := by decide
    exact h _ _ hxy
  have hK := card_candidates_lower hD (x := x) (y := y) hxk hyk
  have hL := card_candidates_lower hD (x := x) (y := y) hxl hyl
  rw [hx, hy] at hK hL
  have hdeg : ∀ c ∈ candidates D x y l, 4 ≤ freq D (l, c) := fun c hc' =>
    le_trans (by omega) (card_candidates_le_freq hD (Ne.symm hkl) (fun b hb =>
      candidate_rectangle hS hxy hxl hxk hyl hyk (Ne.symm hkl) hU hc' hb))
  have hsum := group_sum_lower (D := D) l (candidates D x y l) (t := 4) (m := 1) hdeg
    (fun c => seventeen_freq_pos hD hS hc (l, c))
  have hle : (candidates D x y l).card ≤ 6 := by
    simpa using card_le_univ (candidates D x y l)
  omega

/-- The unique word through a frequency-one label. -/
theorem exists_unique_incident_of_freq_one {n : ℕ} {D : Design n} {x : Label n}
    (hx : freq D x = 1) : ∃ w, incident D x = {w} :=
  card_eq_one.mp hx

/-- **Leaf structure.**  If two frequency-one labels lie in different groups,
they lie in one common word, which is the unique word through each. -/
theorem seventeen_leaves_same_word (hD : Linear D) (hS : Saturated D)
    (hc : D.card = 17) {x y : Label 6} (hxy : x.1 ≠ y.1) (hx : freq D x = 1)
    (hy : freq D y = 1) :
    ∃ w ∈ D, incident D x = {w} ∧ incident D y = {w} := by
  obtain ⟨_, w, hw, hwx, hwy⟩ := seventeen_leaves_used hD hS hc hxy hx hy
  have hwX : w ∈ incident D x := mem_filter.mpr ⟨hw, hwx⟩
  have hwY : w ∈ incident D y := mem_filter.mpr ⟨hw, hwy⟩
  obtain ⟨u, hu⟩ := card_eq_one.mp hx
  obtain ⟨v, hv⟩ := card_eq_one.mp hy
  rw [hu, mem_singleton] at hwX
  rw [hv, mem_singleton] at hwY
  rw [← hwX] at hu
  rw [← hwY] at hv
  exact ⟨w, hw, hu, hv⟩

/-- If some group other than `i` contains a frequency-one label, group `i`
contains at most one frequency-one label. -/
theorem seventeen_leaf_unique_in_group (hD : Linear D) (hS : Saturated D)
    (hc : D.card = 17) {x y y' : Label 6} (hxy : x.1 ≠ y.1) (hyy' : y.1 = y'.1)
    (hx : freq D x = 1) (hy : freq D y = 1) (hy' : freq D y' = 1) : y = y' := by
  obtain ⟨w, hw, hxw, hyw⟩ := seventeen_leaves_same_word hD hS hc hxy hx hy
  obtain ⟨w', hw', hxw', hyw'⟩ :=
    seventeen_leaves_same_word hD hS hc (by rw [← hyy']; exact hxy) hx hy'
  rw [hxw, singleton_inj] at hxw'
  subst hxw'
  have h1 : w ∈ incident D y := by rw [hyw]; exact mem_singleton_self w
  have h2 : w ∈ incident D y' := by rw [hyw']; exact mem_singleton_self w
  have e1 := (mem_filter.mp h1).2
  have e2 := (mem_filter.mp h2).2
  rw [hyy'] at e1
  exact Prod.ext hyy' (e1.symm.trans e2)

/-! ### Degree two: group profiles -/

/-- Number of frequency-two labels in a group. -/
def lowCount {n : ℕ} (D : Design n) (g : Coord) : ℕ :=
  (univ.filter fun c : Fin n => freq D (g, c) = 2).card

/-- Number of labels of frequency at least three in a group. -/
def highCount {n : ℕ} (D : Design n) (g : Coord) : ℕ :=
  (univ.filter fun c : Fin n => 3 ≤ freq D (g, c)).card

/-- With minimum frequency two, low and high labels partition a group. -/
theorem lowCount_add_highCount (hm : ∀ x : Label 6, 2 ≤ freq D x) (g : Coord) :
    lowCount D g + highCount D g = 6 := by
  have h := filter_card_add_filter_neg_card_eq_card
    (s := (univ : Finset (Fin 6))) (fun c : Fin 6 => freq D (g, c) = 2)
  have heq : (univ.filter fun c : Fin 6 => 3 ≤ freq D (g, c)) =
      univ.filter fun c : Fin 6 => ¬ freq D (g, c) = 2 := by
    apply filter_congr
    intro c _
    have := hm (g, c)
    constructor <;> intro <;> omega
  unfold lowCount highCount
  rw [heq]
  simpa using h

/-- Excess identity: in each group the frequencies exceed two by five in
total. -/
theorem mintwo_group_excess (hc : D.card = 17) (hm : ∀ x : Label 6, 2 ≤ freq D x)
    (g : Coord) : ∑ c : Fin 6, (freq D (g, c) - 2) = 5 := by
  have h : ∑ c : Fin 6, (freq D (g, c) - 2) + ∑ _c : Fin 6, 2 = 17 := by
    rw [← sum_add_distrib, ← hc, ← sum_freq D g]
    exact sum_congr rfl fun c _ => Nat.sub_add_cancel (hm (g, c))
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

/-- Every group of a minimum-two size-17 design has at least one low label
and the profile dichotomy holds: at least four high labels, or at least
three low labels. -/
theorem mintwo_group_profile (hc : D.card = 17) (hm : ∀ x : Label 6, 2 ≤ freq D x)
    (g : Coord) :
    1 ≤ lowCount D g ∧ (4 ≤ highCount D g ∨ 3 ≤ lowCount D g) := by
  have hp := lowCount_add_highCount hm g
  obtain ⟨a, ha⟩ := mintwo_low_in_every_group hc hm g
  have h1 : 0 < lowCount D g := by
    unfold lowCount
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩
  exact ⟨h1, by omega⟩

end Seventeen

end LatinGap.Structure17
