import LatinGap
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Symmetries of designs and the normalization used by the size-14/15/16 formulas

A permutation of the four coordinates, and an independent permutation of the
values in each coordinate, preserve linearity, saturation, the number of
words and (after transport of labels) every frequency.  We use them to put a
minimum-frequency label at `(0,0)`, its words at `(0,k,k,k)`, and to sort the
remaining labels of every coordinate by frequency.
-/

namespace LatinGap.Small

open Finset

variable {n : ℕ}

/-! ## Permuting coordinates -/

/-- Precomposition of every word with a coordinate permutation. -/
def coordEquiv (π : Equiv.Perm Coord) : Word n ≃ Word n where
  toFun w := w ∘ π
  invFun w := w ∘ π.symm
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

/-- The design with permuted coordinates. -/
def permCoords (π : Equiv.Perm Coord) (D : Design n) : Design n :=
  D.map (coordEquiv π).toEmbedding

theorem mem_permCoords {π : Equiv.Perm Coord} {D : Design n} {v : Word n} :
    v ∈ permCoords π D ↔ v ∘ π.symm ∈ D := by
  simp [permCoords, Finset.mem_map_equiv, coordEquiv]

theorem card_permCoords (π : Equiv.Perm Coord) (D : Design n) :
    (permCoords π D).card = D.card := by
  simp [permCoords]

theorem used_permCoords {π : Equiv.Perm Coord} {D : Design n} {i j : Coord} {a b : Fin n} :
    Used (permCoords π D) (i, a) (j, b) ↔ Used D (π i, a) (π j, b) := by
  constructor
  · rintro ⟨hij, v, hv, hi, hj⟩
    refine ⟨fun h => hij (π.injective h), v ∘ π.symm, mem_permCoords.mp hv, ?_, ?_⟩ <;>
      simpa using ‹_›
  · rintro ⟨hij, w, hw, hi, hj⟩
    refine ⟨fun h => hij (congrArg π h), w ∘ π, mem_permCoords.mpr (by
      simpa [Function.comp_def] using hw), hi, hj⟩

theorem linear_permCoords {π : Equiv.Perm Coord} {D : Design n} (hL : Linear D) :
    Linear (permCoords π D) := by
  intro u hu v hv i j hij hi hj
  have hu' := mem_permCoords.mp hu
  have hv' := mem_permCoords.mp hv
  have h := hL hu' hv' (i := π i) (j := π j) (fun h => hij (π.injective h))
    (by simpa using hi) (by simpa using hj)
  funext k
  have := congrFun h (π k)
  simpa using this

theorem saturated_permCoords {π : Equiv.Perm Coord} {D : Design n} (hS : Saturated D) :
    Saturated (permCoords π D) := by
  intro v
  obtain ⟨i, j, h⟩ := hS (v ∘ π.symm)
  refine ⟨π.symm i, π.symm j, ?_⟩
  apply used_permCoords.mpr
  simpa using h

theorem freq_permCoords (π : Equiv.Perm Coord) (D : Design n) (i : Coord) (a : Fin n) :
    freq (permCoords π D) (i, a) = freq D (π i, a) := by
  unfold freq incident
  rw [permCoords, Finset.filter_map, Finset.card_map]
  congr 1

/-! ## Permuting values inside each coordinate -/

/-- Apply a value permutation in every coordinate. -/
def valueEquiv (σ : Coord → Equiv.Perm (Fin n)) : Word n ≃ Word n where
  toFun w i := σ i (w i)
  invFun w i := (σ i).symm (w i)
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

/-- The relabelled design. -/
def relabel (σ : Coord → Equiv.Perm (Fin n)) (D : Design n) : Design n :=
  D.map (valueEquiv σ).toEmbedding

theorem mem_relabel {σ : Coord → Equiv.Perm (Fin n)} {D : Design n} {v : Word n} :
    v ∈ relabel σ D ↔ (fun i => (σ i).symm (v i)) ∈ D := by
  simp [relabel, Finset.mem_map_equiv, valueEquiv]

theorem map_mem_relabel {σ : Coord → Equiv.Perm (Fin n)} {D : Design n} {w : Word n}
    (hw : w ∈ D) : (fun i => σ i (w i)) ∈ relabel σ D := by
  apply mem_relabel.mpr
  simpa using hw

theorem card_relabel (σ : Coord → Equiv.Perm (Fin n)) (D : Design n) :
    (relabel σ D).card = D.card := by
  simp [relabel]

theorem used_relabel {σ : Coord → Equiv.Perm (Fin n)} {D : Design n} {i j : Coord}
    {a b : Fin n} :
    Used (relabel σ D) (i, a) (j, b) ↔ Used D (i, (σ i).symm a) (j, (σ j).symm b) := by
  constructor
  · rintro ⟨hij, v, hv, hi, hj⟩
    exact ⟨hij, _, mem_relabel.mp hv, by simp [hi], by simp [hj]⟩
  · rintro ⟨hij, w, hw, hi, hj⟩
    exact ⟨hij, _, map_mem_relabel hw, by simp [hi], by simp [hj]⟩

theorem linear_relabel {σ : Coord → Equiv.Perm (Fin n)} {D : Design n} (hL : Linear D) :
    Linear (relabel σ D) := by
  intro u hu v hv i j hij hi hj
  have h := hL (mem_relabel.mp hu) (mem_relabel.mp hv) hij (by simp [hi]) (by simp [hj])
  funext k
  have := congrFun h k
  simpa using this

theorem saturated_relabel {σ : Coord → Equiv.Perm (Fin n)} {D : Design n}
    (hS : Saturated D) : Saturated (relabel σ D) := by
  intro v
  obtain ⟨i, j, h⟩ := hS (fun k => (σ k).symm (v k))
  exact ⟨i, j, used_relabel.mpr h⟩

theorem freq_relabel (σ : Coord → Equiv.Perm (Fin n)) (D : Design n) (i : Coord)
    (a : Fin n) : freq (relabel σ D) (i, a) = freq D (i, (σ i).symm a) := by
  unfold freq incident
  rw [relabel, Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro w _
  simp [valueEquiv, Equiv.eq_symm_apply]

/-! ## Sorted enumerations -/

/-- Any finset can be enumerated injectively in nondecreasing order of a key. -/
theorem exists_sorted_enum {α : Type*} [DecidableEq α] (s : Finset α) (key : α → ℕ) :
    ∃ e : Fin s.card → α, (∀ k, e k ∈ s) ∧ Function.Injective e ∧ Monotone (key ∘ e) := by
  let e0 : Fin s.card ≃ s := s.equivFin.symm
  let f : Fin s.card → ℕ := fun k => key (e0 k)
  refine ⟨fun k => (e0 (Tuple.sort f k) : α), fun k => (e0 _).2, ?_, ?_⟩
  · intro a b h
    exact (Tuple.sort f).injective (e0.injective (Subtype.ext h))
  · exact Tuple.monotone_sort f


/-- A permutation of `Fin n` with a prescribed injective prefix, sorted by a key after it. -/
theorem exists_perm_prefix {p : ℕ} (hp : p ≤ n) (pre : Fin p → Fin n)
    (hinj : Function.Injective pre) (key : Fin n → ℕ) :
    ∃ τ : Equiv.Perm (Fin n), (∀ k : Fin p, τ ⟨k, lt_of_lt_of_le k.2 hp⟩ = pre k) ∧
      ∀ a b : Fin n, p ≤ a.val → a ≤ b → key (τ a) ≤ key (τ b) := by
  classical
  let R : Finset (Fin n) := univ \ univ.image pre
  have hR : R.card = n - p := by
    have h1 : (univ.image pre).card = p := by
      rw [card_image_of_injective _ hinj]; simp
    have h2 : univ.image pre ⊆ (univ : Finset (Fin n)) := subset_univ _
    simp only [R, card_sdiff_of_subset h2, h1, card_univ, Fintype.card_fin]
  obtain ⟨e, heR, heinj, hemono⟩ := exists_sorted_enum R key
  let f : Fin n → Fin n := fun a =>
    if h : a.val < p then pre ⟨a.val, h⟩ else e ⟨a.val - p, by rw [hR]; omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    simp only [f] at hab
    by_cases ha : a.val < p <;> by_cases hb : b.val < p <;> simp only [ha, hb, dite_true,
      dite_false] at hab
    · exact Fin.ext (by simpa using congrArg Fin.val (hinj hab))
    · exfalso
      have hmem := heR ⟨b.val - p, by rw [hR]; omega⟩
      rw [← hab] at hmem
      simp [R] at hmem
    · exfalso
      have hmem := heR ⟨a.val - p, by rw [hR]; omega⟩
      rw [hab] at hmem
      simp [R] at hmem
    · have := congrArg Fin.val (heinj hab)
      simp only at this
      exact Fin.ext (by omega)
  have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  refine ⟨Equiv.ofBijective f hfbij, ?_, ?_⟩
  · intro k
    simp [f, k.2]
  · intro a b ha hab
    have hb : p ≤ b.val := le_trans ha hab
    simp only [Equiv.ofBijective_apply, f, show ¬ a.val < p by omega,
      show ¬ b.val < p by omega, dite_false]
    exact hemono (show (⟨a.val - p, _⟩ : Fin R.card) ≤ ⟨b.val - p, _⟩ from by
      simp only [Fin.mk_le_mk]; have := Fin.le_iff_val_le_val.mp hab; omega)

/-! ## The normalized form -/

/-- The normalization assumed by every size-14/15/16 formula with minimum frequency `m`. -/
structure Normal (D : Design 6) (m : ℕ) : Prop where
  minFreq : ∀ x, m ≤ freq D x
  anchor : freq D (0, 0) = m
  anchorWords : ∀ k : Fin 6, k.val < m → (fun i : Coord => if i = 0 then 0 else k) ∈ D
  sort0 : ∀ a b : Fin 6, 1 ≤ a.val → a ≤ b → freq D (0, a) ≤ freq D (0, b)
  sortG : ∀ g : Coord, g ≠ 0 → ∀ a b : Fin 6, m ≤ a.val → a ≤ b →
    freq D (g, a) ≤ freq D (g, b)
  sortAnchor : ∀ a b : Fin 6, b.val < m → a ≤ b → freq D (1, a) ≤ freq D (1, b)

theorem freq_le_six {D : Design 6} (hL : Linear D) (x : Label 6) : freq D x ≤ 6 := by
  obtain ⟨j, hj⟩ : ∃ j : Coord, x.1 ≠ j :=
    ⟨if x.1 = 0 then 1 else 0, by split_ifs with h <;> simp [h]⟩
  rw [← card_neighbors hL hj]
  simpa using card_le_univ (neighbors D x j)

/-- Normalization when the minimum-frequency label already lies in coordinate `0`. -/
theorem exists_normal_of_zero {D : Design 6} (hL : Linear D) (hS : Saturated D) {m : ℕ}
    (hmin : ∀ x, m ≤ freq D x) {a0 : Fin 6} (hm : freq D (0, a0) = m) :
    ∃ D' : Design 6, Linear D' ∧ Saturated D' ∧ D'.card = D.card ∧ Normal D' m := by
  classical
  subst hm
  set r := freq D (0, a0) with hr
  have hr6 : r ≤ 6 := freq_le_six hL _
  obtain ⟨e, heI, heinj, hemono⟩ :=
    exists_sorted_enum (incident D (0, a0)) (fun w => freq D (1, w 1))
  -- every anchor word contains the anchor label and lies in `D`
  have heD (k) : e k ∈ D := (mem_filter.mp (heI k)).1
  have he0 (k) : e k 0 = a0 := (mem_filter.mp (heI k)).2
  have hpre (g : Coord) (hg : g ≠ 0) : Function.Injective (fun k : Fin r => e k g) := by
    intro k k' h
    apply heinj
    exact hL (heD k) (heD k') (i := 0) (j := g) (Ne.symm hg)
      ((he0 k).trans (he0 k').symm) h
  have hpre0 : Function.Injective (fun _ : Fin 1 => a0) := by
    intro a b _; exact Subsingleton.elim a b
  obtain ⟨τ0, hτ0pre, hτ0sort⟩ := exists_perm_prefix (n := 6) (p := 1) (by norm_num)
    (fun _ => a0) hpre0 (fun b => freq D (0, b))
  choose τ hτpre hτsort using fun g : {g : Coord // g ≠ 0} =>
    exists_perm_prefix (n := 6) (p := r) hr6 (fun k => e k g.1) (hpre g.1 g.2)
      (fun b => freq D (g.1, b))
  let T : Coord → Equiv.Perm (Fin 6) := fun g => if h : g = 0 then τ0 else τ ⟨g, h⟩
  have hT0 : T 0 = τ0 := by simp [T]
  have hTg (g : Coord) (hg : g ≠ 0) : T g = τ ⟨g, hg⟩ := by simp [T, hg]
  let σ : Coord → Equiv.Perm (Fin 6) := fun g => (T g).symm
  have hfreq (g : Coord) (a : Fin 6) : freq (relabel σ D) (g, a) = freq D (g, T g a) := by
    rw [freq_relabel]; simp [σ]
  refine ⟨relabel σ D, linear_relabel hL, saturated_relabel hS, card_relabel σ D, ?_⟩
  refine ⟨fun x => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show x = (x.1, x.2) from rfl, hfreq]; exact hmin _
  · have h : τ0 0 = a0 := hτ0pre 0
    rw [hfreq, hT0, h]
  · intro k hk
    have hmem := map_mem_relabel (σ := σ) (heD ⟨k.val, hk⟩)
    convert hmem using 1
    funext i
    by_cases hi : i = 0
    · subst hi
      have h : τ0 0 = a0 := hτ0pre 0
      simp only [↓reduceIte]
      show (0 : Fin 6) = (T 0).symm (e ⟨k.val, hk⟩ 0)
      rw [hT0, he0]
      exact ((Equiv.symm_apply_eq τ0).mpr h.symm).symm
    · have h : τ ⟨i, hi⟩ k = e ⟨k.val, hk⟩ i := hτpre ⟨i, hi⟩ ⟨k.val, hk⟩
      simp only [hi, ↓reduceIte]
      show k = (T i).symm (e ⟨k.val, hk⟩ i)
      rw [hTg i hi]
      exact ((Equiv.symm_apply_eq _).mpr h.symm).symm
  · intro a b ha hab
    rw [hfreq, hfreq, hT0]; exact hτ0sort a b ha hab
  · intro g hg a b ha hab
    rw [hfreq, hfreq, hTg g hg]; exact hτsort ⟨g, hg⟩ a b ha hab
  · intro a b hb hab
    have ha : a.val < r := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hab) hb
    rw [hfreq, hfreq, hTg 1 (by decide)]
    have h1 : τ ⟨1, by decide⟩ a = e ⟨a.val, ha⟩ 1 := hτpre ⟨1, by decide⟩ ⟨a.val, ha⟩
    have h2 : τ ⟨1, by decide⟩ b = e ⟨b.val, hb⟩ 1 := hτpre ⟨1, by decide⟩ ⟨b.val, hb⟩
    rw [h1, h2]
    exact hemono (show (⟨a.val, ha⟩ : Fin r) ≤ ⟨b.val, hb⟩ from hab)

/-- Normalization of an arbitrary design with a label of minimum frequency `m`. -/
theorem exists_normal {D : Design 6} (hL : Linear D) (hS : Saturated D) {m : ℕ}
    (hmin : ∀ x, m ≤ freq D x) {x : Label 6} (hx : freq D x = m) :
    ∃ D' : Design 6, Linear D' ∧ Saturated D' ∧ D'.card = D.card ∧ Normal D' m := by
  let π : Equiv.Perm Coord := Equiv.swap 0 x.1
  have hfreq (i : Coord) (a : Fin 6) : freq (permCoords π D) (i, a) = freq D (π i, a) :=
    freq_permCoords π D i a
  obtain ⟨D', h1, h2, h3, h4⟩ := exists_normal_of_zero (D := permCoords π D)
    (linear_permCoords hL) (saturated_permCoords hS)
    (fun y => by rw [show y = (y.1, y.2) from rfl, hfreq]; exact hmin _)
    (a0 := x.2) (by rw [hfreq]; simpa [π] using hx)
  exact ⟨D', h1, h2, h3.trans (card_permCoords π D), h4⟩

end LatinGap.Small

#print axioms LatinGap.Small.exists_normal
