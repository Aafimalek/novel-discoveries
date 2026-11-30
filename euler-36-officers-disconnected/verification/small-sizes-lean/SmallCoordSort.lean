import SmallCases
import SmallT5

/-!
# Minimum frequency one: sorting coordinates 1, 2, 3 by the frequency of label 0

For minimum frequency one the normalized anchor word is `(0,0,0,0)`, which every
permutation of the coordinates fixes.  A permutation fixing coordinate `0` therefore
preserves `Normal D 1`, so we may also assume `f(1,0) ≤ f(2,0) ≤ f(3,0)`.
The clause family `chkCoordSort` (`[¬T(g,0,d), T(g+1,0,d)]`, `g = 1, 2`) states this.
-/

namespace LatinGap.Small

open Finset

/-- The coordinates `1, 2, 3` sorted by the frequency of label `0`. -/
def CoordSorted (D : Design 6) : Prop :=
  freq D (1, 0) ≤ freq D (2, 0) ∧ freq D (2, 0) ≤ freq D (3, 0)

theorem normal_permCoords_one {D : Design 6} (h : Normal D 1) {π : Equiv.Perm Coord}
    (hπ : π 0 = 0) : Normal (permCoords π D) 1 := by
  have hf (i : Coord) (a : Fin 6) : freq (permCoords π D) (i, a) = freq D (π i, a) :=
    freq_permCoords π D i a
  refine ⟨fun x => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show x = (x.1, x.2) from rfl, hf]; exact h.minFreq _
  · rw [hf, hπ]; exact h.anchor
  · intro k hk
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0
    apply mem_permCoords.mpr
    have h0 := h.anchorWords 0 (by decide)
    convert h0 using 1
    funext i
    simp
  · intro a b ha hab
    rw [hf, hf, hπ]; exact h.sort0 a b ha hab
  · intro g hg a b ha hab
    rw [hf, hf]
    refine h.sortG (π g) ?_ a b ha hab
    intro e; apply hg; apply π.injective; rw [e, hπ]
  · intro a b hb hab
    have : a = b := Fin.ext (by have := Fin.le_iff_val_le_val.mp hab; omega)
    rw [this]

/-- Every normalized design of minimum frequency one has a coordinate-sorted copy. -/
theorem exists_coordSorted {D : Design 6} (h : Normal D 1) :
    ∃ π : Equiv.Perm Coord, Normal (permCoords π D) 1 ∧ CoordSorted (permCoords π D) := by
  have hf (π : Equiv.Perm Coord) (i : Coord) :
      freq (permCoords π D) (i, 0) = freq D (π i, 0) := freq_permCoords π D i 0
  -- `key π` with the images of `1, 2, 3` under `π` given explicitly
  have key : ∀ (π : Equiv.Perm Coord) (p1 p2 p3 : Coord), π 0 = 0 → π 1 = p1 → π 2 = p2 →
      π 3 = p3 → freq D (p1, 0) ≤ freq D (p2, 0) → freq D (p2, 0) ≤ freq D (p3, 0) →
      ∃ π : Equiv.Perm Coord, Normal (permCoords π D) 1 ∧ CoordSorted (permCoords π D) :=
    fun π p1 p2 p3 h0 e1 e2 e3 h12 h23 => ⟨π, normal_permCoords_one h h0, by
      unfold CoordSorted; rw [hf, hf, hf, e1, e2, e3]; exact ⟨h12, h23⟩⟩
  rcases le_total (freq D (1, 0)) (freq D (2, 0)) with a | a <;>
    rcases le_total (freq D (2, 0)) (freq D (3, 0)) with b | b <;>
    rcases le_total (freq D (1, 0)) (freq D (3, 0)) with c | c
  · exact key 1 1 2 3 rfl rfl rfl rfl a b
  · exact key 1 1 2 3 rfl rfl rfl rfl a b
  · exact key (Equiv.swap 2 3) 1 3 2 (by decide) (by decide) (by decide) (by decide) c b
  · exact key (Equiv.swap 2 3 * Equiv.swap 1 2) 3 1 2 (by decide) (by decide) (by decide)
      (by decide) c a
  · exact key (Equiv.swap 1 2) 2 1 3 (by decide) (by decide) (by decide) (by decide) a c
  · exact key (Equiv.swap 1 2 * Equiv.swap 2 3) 2 3 1 (by decide) (by decide) (by decide)
      (by decide) b c
  · exact key (Equiv.swap 1 3) 3 2 1 (by decide) (by decide) (by decide) (by decide) b a
  · exact key (Equiv.swap 1 3) 3 2 1 (by decide) (by decide) (by decide) (by decide) b a

/-! ## Clauses and validity under coordinate sorting -/

/-- `[¬T(g,0,d), T(g+1,0,d)]` for `g ∈ {1,2}` and `2 ≤ d ≤ 6`. -/
def chkCoordSort : List Sat.Literal → Bool
  | [.neg t, .pos t'] =>
      decide (t' = t + 36) &&
        ((decide (tIdx 1 0 2 ≤ t) && decide (t ≤ tIdx 1 0 6)) ||
          (decide (tIdx 2 0 2 ≤ t) && decide (t ≤ tIdx 2 0 6)))
  | _ => false

/-- Clauses true for every normalized, coordinate-sorted design. -/
def ValidC (N : ℕ) (c : List Sat.Literal) : Prop :=
  ∀ D : Design 6, Hyp D N 1 → CoordSorted D → (val D).satisfies c

theorem validC_of_valid {N : ℕ} {c : List Sat.Literal} (h : Valid N 1 c) : ValidC N c :=
  fun D H _ => h D H

theorem chkCoordSort_valid {N : ℕ} (c : List Sat.Literal) (h : chkCoordSort c = true) :
    ValidC N c := by
  intro D _ hC
  unfold chkCoordSort at h
  split at h
  · rename_i t t'
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hg⟩ := h
    by_cases hT : val D t
    · apply lit_pos (i := t + 36) (by simp)
      rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [tIdx] at h1 h2
        have ht : t = tIdx 1 0 (t - 1548 + 1) := by unfold tIdx; omega
        have ht' : t + 36 = tIdx 2 0 (t - 1548 + 1) := by unfold tIdx; omega
        rw [ht, val_thr _ _ _ (by norm_num) (by norm_num) (by omega) (by omega)] at hT
        rw [ht', val_thr _ _ _ (by norm_num) (by norm_num) (by omega) (by omega)]
        exact le_trans hT hC.1
      · simp only [tIdx] at h1 h2
        have ht : t = tIdx 2 0 (t - 1584 + 1) := by unfold tIdx; omega
        have ht' : t + 36 = tIdx 3 0 (t - 1584 + 1) := by unfold tIdx; omega
        rw [ht, val_thr _ _ _ (by norm_num) (by norm_num) (by omega) (by omega)] at hT
        rw [ht', val_thr _ _ _ (by norm_num) (by norm_num) (by omega) (by omega)]
        exact le_trans hT hC.2
    · exact lit_neg (i := t) (by simp) hT
  · simp at h

/-- The checker of the coordinate-sorted minimum-one formulas (with matching and t5 clauses). -/
def okClauseC (N : ℕ) (c : List Sat.Literal) : Bool :=
  okClauseM N c || chkCoordSort c || chkT5 N c

theorem valid_okClauseC {N : ℕ} (c : List Sat.Literal) (h : okClauseC N c = true) :
    ValidC N c := by
  simp only [okClauseC, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact validC_of_valid (valid_okClauseM c h)
  · exact chkCoordSort_valid c h
  · exact validC_of_valid (fun _ H => chkT5_sound H h)

theorem validC_of_cube {N : ℕ} {ok : List Sat.Literal → Bool}
    (hok : ∀ c, ok c = true → ValidC N c) (cube : List Sat.Literal) (f : Sat.Fmla)
    (hf : f.proof []) (hall : f.all (fun c => ok c || unitOf cube c) = true) :
    ValidC N (cube.map Sat.Literal.negate) := by
  intro D H hC
  by_contra hneg
  have hcube : ∀ l ∈ cube, LitTrue (val D) l := by
    intro l hl
    by_contra hl'
    exact hneg (satisfies_of_mem (List.mem_map_of_mem hl) (litTrue_negate hl'))
  refine hf (val D) ⟨fun c hc => ?_⟩
  have h := List.all_eq_true.mp hall c hc
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hok c h D H hC
  · rcases c with _ | ⟨l, _ | ⟨l2, t⟩⟩
    · exact absurd h (by simp [unitOf])
    · obtain ⟨l', hl', he⟩ := List.any_eq_true.mp (show cube.any (litEqb l) = true from h)
      rw [litEqb_eq he]
      exact satisfies_of_mem (List.mem_singleton_self _) (hcube l' hl')
    · exact absurd h (by simp [unitOf])

def AllValidC (N : ℕ) : List (List Sat.Literal) → Prop
  | [] => True
  | c :: L => ValidC N c ∧ AllValidC N L

theorem AllValidC.mem {N : ℕ} {L : List (List Sat.Literal)} (h : AllValidC N L) :
    ∀ c ∈ L, ValidC N c := by
  induction L with
  | nil => simp
  | cons c' L ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact ih h.2 c hc

theorem validC_of_lemmas {N : ℕ} {ok : List Sat.Literal → Bool}
    (hok : ∀ c, ok c = true → ValidC N c) (L : List (List Sat.Literal))
    (hL : ∀ c ∈ L, ValidC N c) :
    ∀ c, (ok c || L.any (clEqb c)) = true → ValidC N c := by
  intro c h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hok c h
  · obtain ⟨c', hc', he⟩ := List.any_eq_true.mp h
    rw [clEqb_eq he]
    exact hL c' hc'

/-- A valid empty clause excludes every design of size `N` with minimum frequency one. -/
theorem no_design_of_validC {N : ℕ} (h : ValidC N []) {D : Design 6} (hL : Linear D)
    (hS : Saturated D) (hC : D.card = N) (hmin : ∀ x, 1 ≤ freq D x) {x : Label 6}
    (hx : freq D x = 1) : False := by
  obtain ⟨D', h1, h2, h3, h4⟩ := exists_normal hL hS hmin hx
  obtain ⟨π, hn, hs⟩ := exists_coordSorted h4
  exact h _ ⟨linear_permCoords h1, saturated_permCoords h2,
    (card_permCoords π D').trans (h3.trans hC), hn⟩ hs

end LatinGap.Small

#print axioms LatinGap.Small.exists_coordSorted
#print axioms LatinGap.Small.valid_okClauseC
#print axioms LatinGap.Small.validC_of_cube
#print axioms LatinGap.Small.no_design_of_validC
