import SmallAnchorSym

/-!
# Minimum frequency two: coordinate `0` has the fewest high labels

Call a label *high* if its frequency is at least three.  Below size 18 with minimum
frequency two, every coordinate has a label of frequency two (`exists_two_in`), so the
anchor can be taken in a coordinate with the fewest high labels.  Relabelling values and
permuting coordinates `1, 2, 3` keep this property (`minHighs_relabel`, `minHighs_perm`),
so it survives the normalization and the anchor-symmetry breaking (`exists_normal_minHighs`).
Clause family `chkMinHighs` (gen.py `--min-highs`): if `f(0,6-p) ≥ 3`, i.e. coordinate `0`
has at least `p` high labels, then any `7 - p` labels of another coordinate include a high one.
-/

namespace LatinGap.Small

open Finset

/-! ## Normalization with the relabelling exposed (proof of `exists_normal_of_zero`) -/

theorem exists_normal_of_zero_relabel {D : Design 6} (hL : Linear D) {m : ℕ}
    (hmin : ∀ x, m ≤ freq D x) {a0 : Fin 6} (hm : freq D (0, a0) = m) :
    ∃ σ : Coord → Equiv.Perm (Fin 6), Normal (relabel σ D) m := by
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
  refine ⟨σ, fun x => ?_, ?_, ?_, ?_, ?_, ?_⟩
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


/-! ## Anchor-symmetry breaking preserving an invariant (proof of `exists_anchorSym`) -/

theorem exists_anchorSym_P {P : Design 6 → Prop}
    (hPσ : ∀ (σ : Coord → Equiv.Perm (Fin 6)) (D : Design 6), P D → P (relabel σ D))
    (hPπ : ∀ (π : Equiv.Perm Coord) (D : Design 6), π 0 = 0 → P D → P (permCoords π D))
    {D : Design 6} (hL : Linear D) (hS : Saturated D) (h : Normal D 2) (hP : P D) :
    ∃ D' : Design 6, Linear D' ∧ Saturated D' ∧ D'.card = D.card ∧ Normal D' 2 ∧
      AnchorSym D' ∧ P D' := by
  classical
  have hW := NormalW.of_normal h
  obtain ⟨⟨g, a⟩, hmem, hmin⟩ := exists_min_image anchorSet (fun p => freq D p)
    ⟨(1, 0), by decide⟩
  obtain ⟨hg, ha⟩ := mem_anchorSet.mp hmem
  have hmin' : ∀ g' : Coord, g' ≠ 0 → ∀ a' : Fin 6, a'.val < 2 →
      freq D (g, a) ≤ freq D (g', a') :=
    fun g' hg' a' ha' => hmin _ (mem_anchorSet.mpr ⟨hg', ha'⟩)
  obtain ⟨D1, hL1, hS1, hC1, hW1, hm1, hP1⟩ : ∃ D1 : Design 6, Linear D1 ∧ Saturated D1 ∧
      D1.card = D.card ∧ NormalW D1 ∧
      (∀ g' : Coord, g' ≠ 0 → ∀ a' : Fin 6, a'.val < 2 → freq D1 (g, 0) ≤ freq D1 (g', a')) ∧
      P D1 := by
    by_cases ha0 : a = 0
    · subst ha0; exact ⟨D, hL, hS, rfl, hW, hmin', hP⟩
    · have ha1 : a = 1 := Fin.ext (by have := Fin.val_ne_of_ne ha0; simp at this; omega)
      subst ha1
      refine ⟨relabel swapAnchor D, linear_relabel hL, saturated_relabel hS,
        card_relabel _ _, normalW_swap hW, fun g' hg' a' ha' => ?_, hPσ _ _ hP⟩
      rw [freq_swapAnchor, freq_swapAnchor]
      simp only [hg, hg', ↓reduceIte, Equiv.swap_apply_left]
      refine hmin' g' hg' _ ?_
      have : a' = 0 ∨ a' = 1 := by
        rcases a' with ⟨k, hk6⟩; simp only [Fin.ext_iff]; simp at ha'; omega
      rcases this with rfl | rfl <;> decide
  set π : Equiv.Perm Coord := Equiv.swap 1 g
  have hπ0 : π 0 = 0 := by
    simp only [π]
    exact Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hg)
  have hπne : ∀ g', g' ≠ 0 → π g' ≠ 0 := by
    intro g' hg' e; apply hg'; apply π.injective; rw [e, hπ0]
  let D2 := permCoords π D1
  have hf2 (i : Coord) (b : Fin 6) : freq D2 (i, b) = freq D1 (π i, b) :=
    freq_permCoords π D1 i b
  have hm2 : ∀ g' : Coord, g' ≠ 0 → ∀ a' : Fin 6, a'.val < 2 →
      freq D2 (1, 0) ≤ freq D2 (g', a') := by
    intro g' hg' a' ha'
    rw [hf2, hf2, show π 1 = g from Equiv.swap_apply_left 1 g]
    exact hm1 _ (hπne g' hg') a' ha'
  have hW2 := normalW_perm hW1 hπ0
  have hP2 : P D2 := hPπ _ _ hπ0 hP1
  by_cases h23 : freq D2 (2, 0) ≤ freq D2 (3, 0)
  · exact ⟨D2, linear_permCoords hL1, saturated_permCoords hS1,
      (card_permCoords π D1).trans hC1, normal_of_W hW2 ⟨hm2, h23⟩, ⟨hm2, h23⟩, hP2⟩
  · set ρ : Equiv.Perm Coord := Equiv.swap 2 3
    have hρ0 : ρ 0 = 0 := by decide
    have hf3 (i : Coord) (b : Fin 6) : freq (permCoords ρ D2) (i, b) = freq D2 (ρ i, b) :=
      freq_permCoords ρ D2 i b
    have hρne : ∀ g', g' ≠ 0 → ρ g' ≠ 0 := by
      intro g' hg' e; apply hg'; apply ρ.injective; rw [e, hρ0]
    have hm3 : AnchorSym (permCoords ρ D2) := by
      refine ⟨fun g' hg' a' ha' => ?_, ?_⟩
      · rw [hf3, hf3, show ρ 1 = 1 by decide]
        exact hm2 _ (hρne g' hg') a' ha'
      · rw [hf3, hf3, show ρ 2 = 3 by decide, show ρ 3 = 2 by decide]; omega
    exact ⟨permCoords ρ D2, linear_permCoords (linear_permCoords hL1),
      saturated_permCoords (saturated_permCoords hS1),
      (card_permCoords ρ D2).trans ((card_permCoords π D1).trans hC1),
      normal_of_W (normalW_perm hW2 hρ0) hm3, hm3, hPπ _ _ hρ0 hP2⟩

/-! ## The number of high labels -/

variable {D : Design 6}

/-- Number of labels of coordinate `g` with frequency at least three. -/
noncomputable def highs (D : Design 6) (g : Coord) : ℕ :=
  (univ.filter fun a : Fin 6 => 3 ≤ freq D (g, a)).card

/-- Coordinate `0` has the least number of high labels. -/
def MinHighs (D : Design 6) : Prop := ∀ g : Coord, highs D 0 ≤ highs D g

theorem highs_permCoords (π : Equiv.Perm Coord) (g : Coord) :
    highs (permCoords π D) g = highs D (π g) := by
  unfold highs
  simp only [freq_permCoords]

theorem highs_relabel (σ : Coord → Equiv.Perm (Fin 6)) (g : Coord) :
    highs (relabel σ D) g = highs D g := by
  classical
  unfold highs
  simp only [freq_relabel]
  have e : (univ.filter fun a : Fin 6 => 3 ≤ freq D (g, (σ g).symm a)) =
      (univ.filter fun b : Fin 6 => 3 ≤ freq D (g, b)).map (σ g).toEmbedding := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h; exact ⟨(σ g).symm a, h, by simp⟩
    · rintro ⟨b, hb, rfl⟩; simpa using hb
  rw [e, card_map]

theorem minHighs_relabel (σ : Coord → Equiv.Perm (Fin 6)) (h : MinHighs D) :
    MinHighs (relabel σ D) := fun g => by
  rw [highs_relabel, highs_relabel]; exact h g

theorem minHighs_perm {π : Equiv.Perm Coord} (hπ : π 0 = 0) (h : MinHighs D) :
    MinHighs (permCoords π D) := fun g => by
  rw [highs_permCoords, highs_permCoords, hπ]; exact h _

/-- Below size 18 with minimum frequency two, every coordinate has a label of frequency two. -/
theorem exists_two_in (hN : D.card < 18) (hmin : ∀ x, 2 ≤ freq D x) (g : Coord) :
    ∃ a : Fin 6, freq D (g, a) = 2 := by
  by_contra hno
  push Not at hno
  have h3 : ∀ a : Fin 6, 3 ≤ freq D (g, a) := fun a =>
    lt_of_le_of_ne (hmin _) (Ne.symm (hno a))
  have hs := sum_freq D g
  have hle : ∑ _a : Fin 6, 3 ≤ ∑ a : Fin 6, freq D (g, a) := sum_le_sum fun a _ => h3 a
  simp at hle
  omega

/-- A normalized, symmetry-broken design whose coordinate `0` has the fewest high labels. -/
theorem exists_normal_minHighs (hL : Linear D) (hS : Saturated D) (hN : D.card < 18)
    (hmin : ∀ x, 2 ≤ freq D x) :
    ∃ D' : Design 6, Linear D' ∧ Saturated D' ∧ D'.card = D.card ∧ Normal D' 2 ∧
      AnchorSym D' ∧ MinHighs D' := by
  classical
  obtain ⟨g, -, hg⟩ := exists_min_image (univ : Finset Coord) (highs D) univ_nonempty
  obtain ⟨a, ha⟩ := exists_two_in hN hmin g
  let π : Equiv.Perm Coord := Equiv.swap 0 g
  let D1 := permCoords π D
  have hf1 (i : Coord) (b : Fin 6) : freq D1 (i, b) = freq D (π i, b) :=
    freq_permCoords π D i b
  have hm1 : MinHighs D1 := fun g' => by
    simp only [D1, highs_permCoords]
    rw [show π 0 = g from Equiv.swap_apply_left 0 g]
    exact hg _ (mem_univ _)
  have hL1 : Linear D1 := linear_permCoords hL
  have hS1 : Saturated D1 := saturated_permCoords hS
  have hmin1 : ∀ x, 2 ≤ freq D1 x := fun x => by
    rw [show x = (x.1, x.2) from rfl, hf1]; exact hmin _
  have ha1 : freq D1 (0, a) = 2 := by
    rw [hf1, show π 0 = g from Equiv.swap_apply_left 0 g]; exact ha
  obtain ⟨σ, hn2⟩ := exists_normal_of_zero_relabel hL1 hmin1 ha1
  have hm2 : MinHighs (relabel σ D1) := minHighs_relabel σ hm1
  obtain ⟨D3, h3L, h3S, h3C, h3N, h3A, h3M⟩ :=
    exists_anchorSym_P (P := MinHighs) (fun τ _ h => minHighs_relabel τ h)
      (fun _ _ hρ h => minHighs_perm hρ h) (linear_relabel hL1) (saturated_relabel hS1) hn2 hm2
  exact ⟨D3, h3L, h3S, h3C.trans ((card_relabel σ D1).trans (card_permCoords π D)), h3N, h3A,
    h3M⟩

/-! ## Clauses -/

/-- The label read off a threshold variable of frequency three in coordinate `g`. -/
def thrLabel (g t : ℕ) : Option ℕ :=
  if 1512 + 36 * g + 2 ≤ t ∧ t < 1512 + 36 * g + 36 ∧ (t - 1512) % 6 = 2 then
    some ((t - 1512 - 36 * g) / 6) else none

/-- Positive literals `T(g,a,3)` with strictly increasing labels `a`. -/
def incLabels (g : ℕ) : List Sat.Literal → Option (List ℕ)
  | [] => some []
  | .pos t :: rest =>
      match thrLabel g t, incLabels g rest with
      | some a, some as => if as.all (fun b => decide (a < b)) then some (a :: as) else none
      | _, _ => none
  | .neg _ :: _ => none

/-- `[¬T(0,6-p,3), T(g,a₁,3), …, T(g,a_{7-p},3)]` for `g ∈ {1,2,3}`, `1 ≤ p ≤ 4`. -/
def chkMinHighsG (g : ℕ) : List Sat.Literal → Bool
  | .neg t0 :: rest =>
      match incLabels g rest with
      | some as =>
          decide (1512 + 2 ≤ t0) && decide (t0 < 1512 + 36) && decide ((t0 - 1512) % 6 = 2) &&
            decide (2 ≤ (t0 - 1512) / 6) && decide ((t0 - 1512) / 6 ≤ 5) &&
            decide (as.length = (t0 - 1512) / 6 + 1)
      | none => false
  | _ => false

def chkMinHighs (c : List Sat.Literal) : Bool :=
  chkMinHighsG 1 c || chkMinHighsG 2 c || chkMinHighsG 3 c

theorem incLabels_spec {g : ℕ} :
    ∀ {c : List Sat.Literal} {as : List ℕ}, incLabels g c = some as →
      as.Nodup ∧ (∀ a ∈ as, a < 6) ∧ ∀ a ∈ as, Sat.Literal.pos (tIdx g a 3) ∈ c
  | [], as, h => by
      simp only [incLabels, Option.some.injEq] at h; subst h; simp
  | .pos t :: rest, as, h => by
      simp only [incLabels] at h
      split at h
      · rename_i a as' ha has
        split_ifs at h with hall
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hnd, hlt, hmem⟩ := incLabels_spec has
        unfold thrLabel at ha
        split_ifs at ha with hcond
        simp only [Option.some.injEq] at ha
        subst ha
        have hall' := List.all_eq_true.mp hall
        refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, ?_, ?_⟩
        · have := hall' _ hm; simp at this
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · omega
          · exact hlt b hb
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · have : t = tIdx g ((t - 1512 - 36 * g) / 6) 3 := by unfold tIdx; omega
            rw [← this]; simp
          · exact List.mem_cons_of_mem _ (hmem b hb)
      · simp at h
  | .neg _ :: _, as, h => by simp [incLabels] at h

theorem chkMinHighsG_valid {N g : ℕ} (hg1 : 1 ≤ g) (hg3 : g ≤ 3) {D : Design 6}
    (H : Hyp D N 2) (hM : MinHighs D) {c : List Sat.Literal} (h : chkMinHighsG g c = true) :
    (val D).satisfies c := by
  classical
  unfold chkMinHighsG at h
  split at h
  · rename_i t0 rest
    split at h
    · rename_i as has
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hlen⟩ := h
      obtain ⟨hnd, hlt, hmem⟩ := incLabels_spec has
      set a0 := (t0 - 1512) / 6 with ha0
      have ht0 : t0 = tIdx 0 a0 3 := by unfold tIdx; omega
      by_cases hT : val D t0
      · rw [ht0, val_thr _ _ _ (by norm_num) (by omega) (by norm_num) (by norm_num)] at hT
        -- coordinate 0 has at least 6 - a0 high labels
        have hge : 6 - a0 ≤ highs D 0 := by
          have hsub : (univ.filter fun b : Fin 6 => a0 ≤ b.val) ⊆
              univ.filter fun b : Fin 6 => 3 ≤ freq D (0, b) := by
            intro b hb
            simp only [mem_filter, mem_univ, true_and] at hb ⊢
            refine le_trans hT ?_
            have e0 : f4 0 = 0 := rfl
            rw [e0]
            exact H.normal.sort0 _ _ (by rw [f6_val_lt a0 (by omega)]; omega)
              (by rw [Fin.le_iff_val_le_val, f6_val_lt a0 (by omega)]; exact hb)
          have hc : (univ.filter fun b : Fin 6 => a0 ≤ b.val).card = 6 - a0 := by
            clear_value a0
            interval_cases a0 <;> decide
          unfold highs; rw [← hc]; exact card_le_card hsub
        have hgh := hM (f4 g)
        by_contra hc
        have hlow : ∀ a ∈ as, freq D (f4 g, f6 a) < 3 := by
          intro a ha
          by_contra hh
          push Not at hh
          apply hc
          apply lit_pos (List.mem_cons_of_mem _ (hmem a ha))
          rw [val_thr _ _ _ (by omega) (hlt a ha) (by norm_num) (by norm_num)]
          exact hh
        have hsub : (univ.filter fun b : Fin 6 => 3 ≤ freq D (f4 g, b)) ⊆
            univ \ (as.map f6).toFinset := by
          intro b hb
          simp only [mem_filter, mem_univ, true_and] at hb
          simp only [mem_sdiff, mem_univ, true_and, List.mem_toFinset, List.mem_map, not_exists,
            not_and]
          intro a ha e
          have := hlow a ha
          rw [e] at this
          omega
        have hinj : (as.map f6).toFinset.card = as.length := by
          rw [List.toFinset_card_of_nodup]
          · simp
          · refine (List.nodup_map_iff_inj_on hnd).mpr ?_
            intro x hx y hy e
            have := congrArg Fin.val e
            rwa [f6_val_lt x (hlt x hx), f6_val_lt y (hlt y hy)] at this
        have := card_le_card hsub
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hinj, hlen] at this
        unfold highs at hgh hge
        omega
      · exact lit_neg (i := t0) (by simp) hT
    · simp at h
  · simp at h

/-- Clauses true for every normalized, symmetry-broken minimum-two design with `MinHighs`. -/
def ValidM (N : ℕ) (c : List Sat.Literal) : Prop :=
  ∀ D : Design 6, Hyp D N 2 → AnchorSym D → MinHighs D → (val D).satisfies c

theorem chkMinHighs_valid {N : ℕ} (c : List Sat.Literal) (h : chkMinHighs c = true) :
    ValidM N c := by
  intro D H _ hM
  simp only [chkMinHighs, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact chkMinHighsG_valid (by norm_num) (by norm_num) H hM h
  · exact chkMinHighsG_valid (by norm_num) (by norm_num) H hM h
  · exact chkMinHighsG_valid (by norm_num) (by norm_num) H hM h

/-- The checker of the min-highs minimum-two formulas. -/
def okClauseMH (N : ℕ) (c : List Sat.Literal) : Bool :=
  okClauseS N c || chkMinHighs c

theorem valid_okClauseMH {N : ℕ} (c : List Sat.Literal) (h : okClauseMH N c = true) :
    ValidM N c := by
  simp only [okClauseMH, Bool.or_eq_true] at h
  rcases h with h | h
  · exact fun D H hA _ => valid_okClauseS c h D H hA
  · exact chkMinHighs_valid c h

theorem validM_of_validS {N : ℕ} {c : List Sat.Literal} (h : ValidS N c) : ValidM N c :=
  fun D H hA _ => h D H hA

theorem validM_of_valid {N : ℕ} {c : List Sat.Literal} (h : Valid N 2 c) : ValidM N c :=
  fun D H _ _ => h D H

theorem validM_of_cube {N : ℕ} {ok : List Sat.Literal → Bool}
    (hok : ∀ c, ok c = true → ValidM N c) (cube : List Sat.Literal) (f : Sat.Fmla)
    (hf : f.proof []) (hall : f.all (fun c => ok c || unitOf cube c) = true) :
    ValidM N (cube.map Sat.Literal.negate) := by
  intro D H hA hM
  by_contra hneg
  have hcube : ∀ l ∈ cube, LitTrue (val D) l := by
    intro l hl
    by_contra hl'
    exact hneg (satisfies_of_mem (List.mem_map_of_mem hl) (litTrue_negate hl'))
  refine hf (val D) ⟨fun c hc => ?_⟩
  have h := List.all_eq_true.mp hall c hc
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hok c h D H hA hM
  · rcases c with _ | ⟨l, _ | ⟨l2, t⟩⟩
    · exact absurd h (by simp [unitOf])
    · obtain ⟨l', hl', he⟩ := List.any_eq_true.mp (show cube.any (litEqb l) = true from h)
      rw [litEqb_eq he]
      exact satisfies_of_mem (List.mem_singleton_self _) (hcube l' hl')
    · exact absurd h (by simp [unitOf])

def AllValidM (N : ℕ) : List (List Sat.Literal) → Prop
  | [] => True
  | c :: L => ValidM N c ∧ AllValidM N L

theorem AllValidM.mem {N : ℕ} {L : List (List Sat.Literal)} (h : AllValidM N L) :
    ∀ c ∈ L, ValidM N c := by
  induction L with
  | nil => simp
  | cons c' L ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact ih h.2 c hc

theorem validM_of_lemmas {N : ℕ} {ok : List Sat.Literal → Bool}
    (hok : ∀ c, ok c = true → ValidM N c) (L : List (List Sat.Literal))
    (hL : ∀ c ∈ L, ValidM N c) :
    ∀ c, (ok c || L.any (clEqb c)) = true → ValidM N c := by
  intro c h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hok c h
  · obtain ⟨c', hc', he⟩ := List.any_eq_true.mp h
    rw [clEqb_eq he]
    exact hL c' hc'

/-- A valid empty clause excludes every design of size `N < 18` with minimum frequency two. -/
theorem no_design_of_validM {N : ℕ} (hN : N < 18) (h : ValidM N []) {D : Design 6}
    (hL : Linear D) (hS : Saturated D) (hC : D.card = N) (hmin : ∀ x, 2 ≤ freq D x)
    {x : Label 6} (_hx : freq D x = 2) : False := by
  obtain ⟨D', h1, h2, h3, h4, h5, h6⟩ := exists_normal_minHighs hL hS (by omega) hmin
  exact h D' ⟨h1, h2, h3.trans hC, h4⟩ h5 h6

end LatinGap.Small

#print axioms LatinGap.Small.exists_normal_minHighs
#print axioms LatinGap.Small.valid_okClauseMH
#print axioms LatinGap.Small.validM_of_cube
#print axioms LatinGap.Small.no_design_of_validM
