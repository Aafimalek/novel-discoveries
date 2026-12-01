import SmallCases

/-!
# Minimum frequency two: symmetry of the two anchor words

For minimum frequency two the normalized anchor words are `(0,0,0,0)` and `(0,1,1,1)`.
Permutations of coordinates `1, 2, 3`, and the simultaneous swap of the values `0, 1` in
coordinates `1, 2, 3`, map this pair of words to itself and keep every other part of the
normalization except the order `f(1,0) ≤ f(1,1)`.  Using them we may assume (`AnchorSym`)
that `f(1,0)` is least among `f(g,a)`, `g ∈ {1,2,3}`, `a ∈ {0,1}`, and `f(2,0) ≤ f(3,0)`;
the order `f(1,0) ≤ f(1,1)` then holds again.  Clause family `chkAnchorSym`
(gen.py `--anchor-sym`).
-/

namespace LatinGap.Small

open Finset

variable {D : Design 6}

/-- `Normal D 2` without the order of the two anchor labels of coordinate `1`. -/
structure NormalW (D : Design 6) : Prop where
  minFreq : ∀ x, 2 ≤ freq D x
  anchor : freq D (0, 0) = 2
  anchorWords : ∀ k : Fin 6, k.val < 2 → (fun i : Coord => if i = 0 then 0 else k) ∈ D
  sort0 : ∀ a b : Fin 6, 1 ≤ a.val → a ≤ b → freq D (0, a) ≤ freq D (0, b)
  sortG : ∀ g : Coord, g ≠ 0 → ∀ a b : Fin 6, 2 ≤ a.val → a ≤ b →
    freq D (g, a) ≤ freq D (g, b)

/-- The symmetry-breaking conditions on the anchor labels. -/
structure AnchorSym (D : Design 6) : Prop where
  min1 : ∀ g : Coord, g ≠ 0 → ∀ a : Fin 6, a.val < 2 → freq D (1, 0) ≤ freq D (g, a)
  ord23 : freq D (2, 0) ≤ freq D (3, 0)

theorem NormalW.of_normal (h : Normal D 2) : NormalW D :=
  ⟨h.minFreq, h.anchor, h.anchorWords, h.sort0, h.sortG⟩

theorem normal_of_W (h : NormalW D) (hs : AnchorSym D) : Normal D 2 := by
  refine ⟨h.minFreq, h.anchor, h.anchorWords, h.sort0, h.sortG, fun a b hb hab => ?_⟩
  by_cases e : a = b
  · rw [e]
  · have ha : a.val < b.val := lt_of_le_of_ne (Fin.le_iff_val_le_val.mp hab)
      (fun h => e (Fin.ext h))
    have ea : a = 0 := Fin.ext (by simp; omega)
    have eb : b = 1 := Fin.ext (by simp; omega)
    rw [ea, eb]
    exact hs.min1 1 (by decide) 1 (by decide)

theorem normalW_perm (h : NormalW D) {π : Equiv.Perm Coord} (hπ : π 0 = 0) :
    NormalW (permCoords π D) := by
  have hf (i : Coord) (a : Fin 6) : freq (permCoords π D) (i, a) = freq D (π i, a) :=
    freq_permCoords π D i a
  refine ⟨fun x => ?_, ?_, ?_, ?_, ?_⟩
  · rw [show x = (x.1, x.2) from rfl, hf]; exact h.minFreq _
  · rw [hf, hπ]; exact h.anchor
  · intro k hk
    apply mem_permCoords.mpr
    convert h.anchorWords k hk using 1
    funext i
    have e : π.symm i = 0 ↔ i = 0 := by rw [Equiv.symm_apply_eq, hπ]
    simp only [Function.comp, e]
  · intro a b ha hab
    rw [hf, hf, hπ]; exact h.sort0 a b ha hab
  · intro g hg a b ha hab
    rw [hf, hf]
    refine h.sortG (π g) ?_ a b ha hab
    intro e; apply hg; apply π.injective; rw [e, hπ]

/-- The swap of the values `0, 1` in coordinates `1, 2, 3`. -/
def swapAnchor : Coord → Equiv.Perm (Fin 6) := fun g =>
  if g = 0 then Equiv.refl _ else Equiv.swap 0 1

theorem freq_swapAnchor (g : Coord) (a : Fin 6) :
    freq (relabel swapAnchor D) (g, a) =
      freq D (g, if g = 0 then a else Equiv.swap (0 : Fin 6) 1 a) := by
  rw [freq_relabel]
  by_cases hg : g = 0 <;> simp [swapAnchor, hg]

theorem normalW_swap (h : NormalW D) : NormalW (relabel swapAnchor D) := by
  refine ⟨fun x => ?_, ?_, ?_, ?_, ?_⟩
  · rw [show x = (x.1, x.2) from rfl, freq_swapAnchor]; exact h.minFreq _
  · rw [freq_swapAnchor]; simpa using h.anchor
  · intro k hk
    apply mem_relabel.mpr
    have hk' : (Equiv.swap (0 : Fin 6) 1 k).val < 2 := by
      have : k = 0 ∨ k = 1 := by
        rcases k with ⟨k, hk6⟩; simp only [Fin.ext_iff]; simp at hk; omega
      rcases this with rfl | rfl <;> decide
    convert h.anchorWords _ hk' using 1
    funext i
    by_cases hi : i = 0
    · simp [hi, swapAnchor]
    · simp [hi, swapAnchor, Equiv.symm_swap]
  · intro a b ha hab
    rw [freq_swapAnchor, freq_swapAnchor]; simpa using h.sort0 a b ha hab
  · intro g hg a b ha hab
    have hb : 2 ≤ b.val := le_trans ha (Fin.le_iff_val_le_val.mp hab)
    have sa : Equiv.swap (0 : Fin 6) 1 a = a :=
      Equiv.swap_apply_of_ne_of_ne (fun e => by rw [e] at ha; simp at ha)
        (fun e => by rw [e] at ha; simp at ha)
    have sb : Equiv.swap (0 : Fin 6) 1 b = b :=
      Equiv.swap_apply_of_ne_of_ne (fun e => by rw [e] at hb; simp at hb)
        (fun e => by rw [e] at hb; simp at hb)
    rw [freq_swapAnchor, freq_swapAnchor]
    simp only [hg, ↓reduceIte, sa, sb]
    exact h.sortG g hg a b ha hab

/-- The six anchor-neighbour labels. -/
def anchorSet : Finset (Coord × Fin 6) := {(1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)}

theorem mem_anchorSet {g : Coord} {a : Fin 6} : (g, a) ∈ anchorSet ↔ g ≠ 0 ∧ a.val < 2 := by
  revert g a; decide

/-- A design with the stated invariants. -/
def Good (D' : Design 6) (D : Design 6) : Prop :=
  Linear D' ∧ Saturated D' ∧ D'.card = D.card ∧ NormalW D'

theorem exists_anchorSym (hL : Linear D) (hS : Saturated D) (h : Normal D 2) :
    ∃ D' : Design 6, Linear D' ∧ Saturated D' ∧ D'.card = D.card ∧ Normal D' 2 ∧
      AnchorSym D' := by
  classical
  have hW := NormalW.of_normal h
  -- a least anchor-neighbour label
  obtain ⟨⟨g, a⟩, hmem, hmin⟩ := exists_min_image anchorSet (fun p => freq D p)
    ⟨(1, 0), by decide⟩
  obtain ⟨hg, ha⟩ := mem_anchorSet.mp hmem
  have hmin' : ∀ g' : Coord, g' ≠ 0 → ∀ a' : Fin 6, a'.val < 2 →
      freq D (g, a) ≤ freq D (g', a') :=
    fun g' hg' a' ha' => hmin _ (mem_anchorSet.mpr ⟨hg', ha'⟩)
  -- step 1: make the least label have value 0
  obtain ⟨D1, hL1, hS1, hC1, hW1, hm1⟩ : ∃ D1 : Design 6, Linear D1 ∧ Saturated D1 ∧
      D1.card = D.card ∧ NormalW D1 ∧
      ∀ g' : Coord, g' ≠ 0 → ∀ a' : Fin 6, a'.val < 2 → freq D1 (g, 0) ≤ freq D1 (g', a') := by
    by_cases ha0 : a = 0
    · subst ha0; exact ⟨D, hL, hS, rfl, hW, hmin'⟩
    · have ha1 : a = 1 := Fin.ext (by have := Fin.val_ne_of_ne ha0; simp at this; omega)
      subst ha1
      refine ⟨relabel swapAnchor D, linear_relabel hL, saturated_relabel hS,
        card_relabel _ _, normalW_swap hW, fun g' hg' a' ha' => ?_⟩
      rw [freq_swapAnchor, freq_swapAnchor]
      simp only [hg, hg', ↓reduceIte, Equiv.swap_apply_left]
      refine hmin' g' hg' _ ?_
      have : a' = 0 ∨ a' = 1 := by
        rcases a' with ⟨k, hk6⟩; simp only [Fin.ext_iff]; simp at ha'; omega
      rcases this with rfl | rfl <;> decide
  -- step 2: move coordinate g to 1
  set π : Equiv.Perm Coord := Equiv.swap 1 g
  have hπ0 : π 0 = 0 := by
    simp only [π]
    exact Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hg)
  have hπne : ∀ g', g' ≠ 0 → π g' ≠ 0 := by
    intro g' hg' e; apply hg'; apply π.injective; rw [e, hπ0]
  let D2 := permCoords π D1
  have hf2 (i : Coord) (b : Fin 6) : freq D2 (i, b) = freq D1 (π i, b) := freq_permCoords π D1 i b
  have hm2 : ∀ g' : Coord, g' ≠ 0 → ∀ a' : Fin 6, a'.val < 2 → freq D2 (1, 0) ≤ freq D2 (g', a') := by
    intro g' hg' a' ha'
    rw [hf2, hf2, show π 1 = g from Equiv.swap_apply_left 1 g]
    exact hm1 _ (hπne g' hg') a' ha'
  have hW2 := normalW_perm hW1 hπ0
  -- step 3: order coordinates 2 and 3
  by_cases h23 : freq D2 (2, 0) ≤ freq D2 (3, 0)
  · exact ⟨D2, linear_permCoords hL1, saturated_permCoords hS1,
      (card_permCoords π D1).trans hC1, normal_of_W hW2 ⟨hm2, h23⟩, ⟨hm2, h23⟩⟩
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
      normal_of_W (normalW_perm hW2 hρ0) hm3, hm3⟩

/-! ## Clauses -/

/-- `[¬T(1,0,d), T(g,a,d)]` for the five other anchor-neighbour labels, and
`[¬T(2,0,d), T(3,0,d)]`, with `3 ≤ d ≤ 6`. -/
def chkAnchorSym : List Sat.Literal → Bool
  | [.neg t, .pos t'] =>
      (decide (tIdx 1 0 3 ≤ t) && decide (t ≤ tIdx 1 0 6) &&
        (decide (t' = t + 6) || decide (t' = t + 36) || decide (t' = t + 42) ||
          decide (t' = t + 72) || decide (t' = t + 78))) ||
      (decide (tIdx 2 0 3 ≤ t) && decide (t ≤ tIdx 2 0 6) && decide (t' = t + 36))
  | _ => false

/-- Clauses true for every normalized design of minimum frequency two with `AnchorSym`. -/
def ValidS (N : ℕ) (c : List Sat.Literal) : Prop :=
  ∀ D : Design 6, Hyp D N 2 → AnchorSym D → (val D).satisfies c

theorem validS_of_valid {N : ℕ} {c : List Sat.Literal} (h : Valid N 2 c) : ValidS N c :=
  fun D H _ => h D H

theorem chkAnchorSym_valid {N : ℕ} (c : List Sat.Literal) (h : chkAnchorSym c = true) :
    ValidS N c := by
  intro D _ hA
  unfold chkAnchorSym at h
  split at h
  · rename_i t t'
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    by_cases hT : val D t
    · apply lit_pos (i := t') (by simp)
      rcases h with ⟨⟨h1, h2⟩, ht'⟩ | ⟨⟨h1, h2⟩, ht'⟩
      · simp only [tIdx] at h1 h2
        set d := t - 1548 + 1
        have ht : t = tIdx 1 0 d := by unfold tIdx; omega
        rw [ht, val_thr _ _ _ (by norm_num) (by norm_num) (by omega) (by omega)] at hT
        have key (g a : ℕ) (hg : g < 4) (ha : a < 2) (hg0 : g ≠ 0) (e : t' = tIdx g a d) :
            val D t' := by
          rw [e, val_thr _ _ _ hg (by omega) (by omega) (by omega)]
          refine le_trans hT (hA.min1 _ ?_ _ ?_)
          · intro h0; have := congrArg Fin.val h0; rw [f4_val_lt g hg] at this; exact hg0 this
          · rw [f6_val_lt a (by omega)]; exact ha
        rcases ht' with (((e | e) | e) | e) | e
        · exact key 1 1 (by norm_num) (by norm_num) (by norm_num) (by unfold tIdx; omega)
        · exact key 2 0 (by norm_num) (by norm_num) (by norm_num) (by unfold tIdx; omega)
        · exact key 2 1 (by norm_num) (by norm_num) (by norm_num) (by unfold tIdx; omega)
        · exact key 3 0 (by norm_num) (by norm_num) (by norm_num) (by unfold tIdx; omega)
        · exact key 3 1 (by norm_num) (by norm_num) (by norm_num) (by unfold tIdx; omega)
      · simp only [tIdx] at h1 h2
        set d := t - 1584 + 1
        have ht : t = tIdx 2 0 d := by unfold tIdx; omega
        have e : t' = tIdx 3 0 d := by unfold tIdx; omega
        rw [ht, val_thr _ _ _ (by norm_num) (by norm_num) (by omega) (by omega)] at hT
        rw [e, val_thr _ _ _ (by norm_num) (by norm_num) (by omega) (by omega)]
        exact le_trans hT hA.ord23
    · exact lit_neg (i := t) (by simp) hT
  · simp at h

/-- The checker of the symmetry-broken minimum-two formulas. -/
def okClauseS (N : ℕ) (c : List Sat.Literal) : Bool :=
  okClause N 2 c || chkAnchorSym c

theorem valid_okClauseS {N : ℕ} (c : List Sat.Literal) (h : okClauseS N c = true) :
    ValidS N c := by
  simp only [okClauseS, Bool.or_eq_true] at h
  rcases h with h | h
  · exact validS_of_valid (valid_okClause c h)
  · exact chkAnchorSym_valid c h

theorem validS_of_cube {N : ℕ} {ok : List Sat.Literal → Bool}
    (hok : ∀ c, ok c = true → ValidS N c) (cube : List Sat.Literal) (f : Sat.Fmla)
    (hf : f.proof []) (hall : f.all (fun c => ok c || unitOf cube c) = true) :
    ValidS N (cube.map Sat.Literal.negate) := by
  intro D H hA
  by_contra hneg
  have hcube : ∀ l ∈ cube, LitTrue (val D) l := by
    intro l hl
    by_contra hl'
    exact hneg (satisfies_of_mem (List.mem_map_of_mem hl) (litTrue_negate hl'))
  refine hf (val D) ⟨fun c hc => ?_⟩
  have h := List.all_eq_true.mp hall c hc
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hok c h D H hA
  · rcases c with _ | ⟨l, _ | ⟨l2, t⟩⟩
    · exact absurd h (by simp [unitOf])
    · obtain ⟨l', hl', he⟩ := List.any_eq_true.mp (show cube.any (litEqb l) = true from h)
      rw [litEqb_eq he]
      exact satisfies_of_mem (List.mem_singleton_self _) (hcube l' hl')
    · exact absurd h (by simp [unitOf])

def AllValidS (N : ℕ) : List (List Sat.Literal) → Prop
  | [] => True
  | c :: L => ValidS N c ∧ AllValidS N L

theorem AllValidS.mem {N : ℕ} {L : List (List Sat.Literal)} (h : AllValidS N L) :
    ∀ c ∈ L, ValidS N c := by
  induction L with
  | nil => simp
  | cons c' L ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact ih h.2 c hc

theorem validS_of_lemmas {N : ℕ} {ok : List Sat.Literal → Bool}
    (hok : ∀ c, ok c = true → ValidS N c) (L : List (List Sat.Literal))
    (hL : ∀ c ∈ L, ValidS N c) :
    ∀ c, (ok c || L.any (clEqb c)) = true → ValidS N c := by
  intro c h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hok c h
  · obtain ⟨c', hc', he⟩ := List.any_eq_true.mp h
    rw [clEqb_eq he]
    exact hL c' hc'

/-- A valid empty clause excludes every design of size `N` with minimum frequency two. -/
theorem no_design_of_validS {N : ℕ} (h : ValidS N []) {D : Design 6} (hL : Linear D)
    (hS : Saturated D) (hC : D.card = N) (hmin : ∀ x, 2 ≤ freq D x) {x : Label 6}
    (hx : freq D x = 2) : False := by
  obtain ⟨D', h1, h2, h3, h4⟩ := exists_normal hL hS hmin hx
  obtain ⟨D'', g1, g2, g3, g4, g5⟩ := exists_anchorSym h1 h2 h4
  exact h D'' ⟨g1, g2, g3.trans (h3.trans hC), g4⟩ g5

end LatinGap.Small

#print axioms LatinGap.Small.exists_anchorSym
#print axioms LatinGap.Small.valid_okClauseS
#print axioms LatinGap.Small.validS_of_cube
#print axioms LatinGap.Small.no_design_of_validS
