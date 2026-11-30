import C14GeometryDeps06

/-!
# Relabeling tools for the non-all-used size-17 families

Transport of `Used`, frequencies and the global zero-overlap hypothesis
under coordinate and label renamings, explicit permutations that place a
few distinct labels at prescribed values, and a normalization that sorts
the free labels of every group by frequency and, among equal frequencies,
by the incidence order used in the archived lexicographic clauses.
-/

set_option maxHeartbeats 400000

namespace LatinGap.PairEncoding.Families
open LatinGap LatinGap.PairEncoding Finset

/-! ## Renaming -/

theorem rename_mem {idx : Coord ≃ Coord} {lab : Coord → Fin 6 ≃ Fin 6} {D : Design 6}
    {w : Word 6} (h : w ∈ D) : renameWords idx lab w ∈ renameDesign idx lab D :=
  Finset.mem_map.mpr ⟨w, h, rfl⟩

theorem rename_used (idx : Coord ≃ Coord) (lab : Coord → Fin 6 ≃ Fin 6) (D : Design 6)
    (g h : Coord) (c d : Fin 6) :
    Used (renameDesign idx lab D) (g, lab g c) (h, lab h d) ↔ Used D (idx g, c) (idx h, d) := by
  constructor
  · rintro ⟨ne, w, hw, h1, h2⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    change lab g (u (idx g)) = lab g c at h1
    change lab h (u (idx h)) = lab h d at h2
    exact ⟨fun e => ne (idx.injective e), u, hu, (lab g).injective h1, (lab h).injective h2⟩
  · rintro ⟨ne, u, hu, h1, h2⟩
    refine ⟨fun e => ne (congrArg idx e), _, rename_mem hu, ?_, ?_⟩
    · change lab g (u (idx g)) = lab g c
      rw [show u (idx g) = c from h1]
    · change lab h (u (idx h)) = lab h d
      rw [show u (idx h) = d from h2]

theorem rename_freq (idx : Coord ≃ Coord) (lab : Coord → Fin 6 ≃ Fin 6) (D : Design 6)
    (g : Coord) (c : Fin 6) :
    freq (renameDesign idx lab D) (g, lab g c) = freq D (idx g, c) :=
  renameDesign_freq idx lab D g c

theorem rename_min {D : Design 6} (min : ∀ x : Label 6, 2 ≤ freq D x)
    (idx : Coord ≃ Coord) (lab : Coord → Fin 6 ≃ Fin 6) :
    ∀ x : Label 6, 2 ≤ freq (renameDesign idx lab D) x := by
  rintro ⟨g, c⟩
  obtain ⟨c', rfl⟩ := (lab g).surjective c
  rw [rename_freq]
  exact min _

/-- A label of frequency two has exactly two words. -/
theorem two_words {D : Design 6} {x : Label 6} (hx : freq D x = 2) :
    ∃ u v : Word 6, u ≠ v ∧ u ∈ D ∧ v ∈ D ∧ u x.1 = x.2 ∧ v x.1 = x.2 ∧
      ∀ w ∈ D, w x.1 = x.2 → w = u ∨ w = v := by
  obtain ⟨u, v, ne, he⟩ := Finset.card_eq_two.mp hx
  have hu : u ∈ incident D x := by rw [he]; simp
  have hv : v ∈ incident D x := by rw [he]; simp
  obtain ⟨huD, hux⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvD, hvx⟩ := Finset.mem_filter.mp hv
  refine ⟨u, v, ne, huD, hvD, hux, hvx, fun w hw hwx => ?_⟩
  have hw' : w ∈ incident D x := Finset.mem_filter.mpr ⟨hw, hwx⟩
  rw [he] at hw'
  simpa using hw'

/-- Any used neighbor of a two-word label sits in one of its two words. -/
theorem used_of_two {D : Design 6} {x : Label 6} {u v : Word 6}
    (hall : ∀ w ∈ D, w x.1 = x.2 → w = u ∨ w = v) {g : Coord} {c : Fin 6}
    (h : Used D x (g, c)) : c = u g ∨ c = v g := by
  obtain ⟨_, w, hw, hx, hc⟩ := h
  rcases hall w hw hx with rfl | rfl
  · exact Or.inl hc.symm
  · exact Or.inr hc.symm

theorem lin_sep {D : Design 6} (lin : Linear D) {u v : Word 6} (hu : u ∈ D) (hv : v ∈ D)
    (ne : u ≠ v) {i g : Coord} (hig : i ≠ g) (hi : u i = v i) : u g ≠ v g :=
  fun hg => ne (lin hu hv hig hi hg)

theorem used_of_word {D : Design 6} {w : Word 6} (hw : w ∈ D) {i j : Coord} (h : i ≠ j) :
    Used D (i, w i) (j, w j) := ⟨h, w, hw, rfl, rfl⟩

/-! ## The global zero-overlap hypothesis in label-symmetric form -/

def SymNoOverlap (D : Design 6) : Prop :=
  ∀ (x y : Label 6) (k : Coord) (c : Fin 6), x.1 ≠ y.1 → ¬ Used D x y →
    freq D x = 2 → freq D y = 2 → Used D x (k, c) → Used D y (k, c) → False

theorem symNoOverlap_of {D : Design 6} (h : NoOverlap D) : SymNoOverlap D := by
  rintro ⟨i, a⟩ ⟨j, b⟩ k c ne hu hx hy h1 h2
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact h ⟨i, j, lt, a, b⟩ k c ⟨hu, hx, hy⟩ ⟨h1, h2⟩
  · exact h ⟨j, i, gt, b, a⟩ k c ⟨fun e => hu (used_symm e), hy, hx⟩ ⟨h2, h1⟩

theorem noOverlap_of {D : Design 6} (h : SymNoOverlap D) : NoOverlap D := by
  intro p k c low ov
  exact h (p.i, p.a) (p.j, p.b) k c (ne_of_lt p.increasing) low.1 low.2.1 low.2.2 ov.1 ov.2

theorem symNoOverlap_rename {D : Design 6} (h : SymNoOverlap D)
    (idx : Coord ≃ Coord) (lab : Coord → Fin 6 ≃ Fin 6) :
    SymNoOverlap (renameDesign idx lab D) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ k c ne hu hx hy h1 h2
  obtain ⟨a', rfl⟩ := (lab i).surjective a
  obtain ⟨b', rfl⟩ := (lab j).surjective b
  obtain ⟨c', rfl⟩ := (lab k).surjective c
  rw [rename_used] at hu h1 h2
  rw [rename_freq] at hx hy
  exact h (idx i, a') (idx j, b') (idx k) c' (fun e => ne (idx.injective e)) hu hx hy h1 h2

/-! ## Explicit permutations -/

private theorem move (σ : Equiv.Perm (Fin 6)) (c t x : Fin 6) (hx : x ≠ c) (ht : σ x ≠ t) :
    (σ.trans (Equiv.swap (σ c) t)) x = σ x :=
  Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hx) ht

private theorem moved (σ : Equiv.Perm (Fin 6)) (c t : Fin 6) :
    (σ.trans (Equiv.swap (σ c) t)) c = t :=
  Equiv.swap_apply_left _ _

theorem exists_perm_two (c0 c1 : Fin 6) (h01 : c0 ≠ c1) :
    ∃ σ : Equiv.Perm (Fin 6), σ c0 = 0 ∧ σ c1 = 1 := by
  let s0 : Equiv.Perm (Fin 6) := Equiv.swap c0 0
  have a0 : s0 c0 = 0 := Equiv.swap_apply_left _ _
  refine ⟨s0.trans (Equiv.swap (s0 c1) 1), ?_, moved s0 c1 1⟩
  rw [move s0 c1 1 c0 h01 (by rw [a0]; decide), a0]

theorem exists_perm_three (c0 c1 c2 : Fin 6) (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    ∃ σ : Equiv.Perm (Fin 6), σ c0 = 0 ∧ σ c1 = 1 ∧ σ c2 = 2 := by
  obtain ⟨s, a0, a1⟩ := exists_perm_two c0 c1 h01
  refine ⟨s.trans (Equiv.swap (s c2) 2), ?_, ?_, moved s c2 2⟩
  · rw [move s c2 2 c0 h02 (by rw [a0]; decide), a0]
  · rw [move s c2 2 c1 h12 (by rw [a1]; decide), a1]

theorem exists_perm_four (c0 c1 c2 c3 : Fin 6) (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h03 : c0 ≠ c3)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) :
    ∃ σ : Equiv.Perm (Fin 6), σ c0 = 0 ∧ σ c1 = 1 ∧ σ c2 = 2 ∧ σ c3 = 3 := by
  obtain ⟨s, a0, a1, a2⟩ := exists_perm_three c0 c1 c2 h01 h02 h12
  refine ⟨s.trans (Equiv.swap (s c3) 3), ?_, ?_, ?_, moved s c3 3⟩
  · rw [move s c3 3 c0 h03 (by rw [a0]; decide), a0]
  · rw [move s c3 3 c1 h13 (by rw [a1]; decide), a1]
  · rw [move s c3 3 c2 h23 (by rw [a2]; decide), a2]

theorem exists_coord_perm (i j : Coord) (h : i ≠ j) :
    ∃ σ : Equiv.Perm Coord, σ 0 = i ∧ σ 1 = j := by
  let s1 : Equiv.Perm Coord := Equiv.swap 0 i
  let j' := s1 j
  have hj' : s1 j' = j := Equiv.swap_apply_self _ _ _
  have nz : j' ≠ 0 := by
    intro e
    apply h
    have := congrArg s1 e
    rw [hj'] at this
    rw [this]
    exact (Equiv.swap_apply_left _ _).symm
  refine ⟨(Equiv.swap 1 j').trans s1, ?_, ?_⟩
  · change s1 (Equiv.swap 1 j' 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) nz.symm]
    exact Equiv.swap_apply_left _ _
  · change s1 (Equiv.swap 1 j' 1) = j
    rw [Equiv.swap_apply_left]
    exact hj'

theorem exists_coord_perm3 (i j k : Coord) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ σ : Equiv.Perm Coord, σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by
  obtain ⟨s, h0, h1⟩ := exists_coord_perm i j hij
  let k' := s.symm k
  have hk' : s k' = k := s.apply_symm_apply k
  have n0 : k' ≠ 0 := fun e => hik (h0.symm.trans (e ▸ hk'))
  have n1 : k' ≠ 1 := fun e => hjk (h1.symm.trans (e ▸ hk'))
  refine ⟨(Equiv.swap 2 k').trans s, ?_, ?_, ?_⟩
  · change s (Equiv.swap 2 k' 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) n0.symm, h0]
  · change s (Equiv.swap 2 k' 1) = j
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) n1.symm, h1]
  · change s (Equiv.swap 2 k' 2) = k
    rw [Equiv.swap_apply_left, hk']

/-! ## Sorting free labels by frequency, then by incidence -/

def groupScore (F : Fin 6 → ℕ) (q : Equiv.Perm (Fin 6)) : ℕ :=
  ∑ c : Fin 6, (6 - c.val) * F (q c)

def degreeScore (f : Coord → Fin 6 → ℕ) (p : LabelPerms) : ℕ :=
  ∑ g : Coord, groupScore (f g) (p g)

/-- 2^108 bounds the incidence objective. -/
def objectiveBase : ℕ := 324518553658426726783156020576256

def fullObjective (f : Coord → Fin 6 → ℕ) (M : IncidenceSystem) (p : LabelPerms) : ℕ :=
  degreeScore f p * objectiveBase + incidenceObjective (pullIncidence M p)

theorem incidenceObjective_lt (M : IncidenceSystem) : incidenceObjective M < objectiveBase := by
  have h0 := matrixScore_bound (M 0)
  have h2 := matrixScore_bound (M 2)
  have h3 := matrixScore_bound (M 3)
  unfold incidenceObjective objectiveBase
  omega

private theorem sum_split_two (T : Fin 6 → ℕ) {a b : Fin 6} (hab : a ≠ b) :
    ∑ c : Fin 6, T c = T a + T b + ∑ c ∈ (Finset.univ.erase a).erase b, T c := by
  have h1 : T a + ∑ c ∈ Finset.univ.erase a, T c = ∑ c : Fin 6, T c :=
    Finset.add_sum_erase Finset.univ T (Finset.mem_univ a)
  have h2 : T b + ∑ c ∈ (Finset.univ.erase a).erase b, T c = ∑ c ∈ Finset.univ.erase a, T c :=
    Finset.add_sum_erase (Finset.univ.erase a) T
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  rw [← h1, ← h2]
  ring

theorem groupScore_swap (F : Fin 6 → ℕ) (q : Equiv.Perm (Fin 6)) {a b : Fin 6} (hab : a < b) :
    groupScore F ((Equiv.swap a b).trans q) + (b.val - a.val) * F (q a) =
      groupScore F q + (b.val - a.val) * F (q b) := by
  have ne : a ≠ b := ne_of_lt hab
  unfold groupScore
  rw [sum_split_two _ ne, sum_split_two (fun c => (6 - c.val) * F (q c)) ne]
  have rest : ∑ c ∈ (Finset.univ.erase a).erase b,
      (6 - c.val) * F (((Equiv.swap a b).trans q) c) =
      ∑ c ∈ (Finset.univ.erase a).erase b, (6 - c.val) * F (q c) := by
    apply Finset.sum_congr rfl
    intro c hc
    obtain ⟨hcb, hc'⟩ := Finset.mem_erase.mp hc
    obtain ⟨hca, _⟩ := Finset.mem_erase.mp hc'
    simp [Equiv.swap_apply_of_ne_of_ne hca hcb]
  rw [rest]
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hb := b.isLt
  have hlt : a.val < b.val := hab
  have e : 6 - a.val = (6 - b.val) + (b.val - a.val) := by omega
  rw [e]
  ring

theorem degreeScore_swap (f : Coord → Fin 6 → ℕ) (p : LabelPerms) (g : Coord) {a b : Fin 6}
    (hab : a < b) :
    degreeScore f (swapFamily p g a b) + (b.val - a.val) * f g (p g a) =
      degreeScore f p + (b.val - a.val) * f g (p g b) := by
  unfold degreeScore
  have h1 : groupScore (f g) (swapFamily p g a b g) +
      ∑ h ∈ Finset.univ.erase g, groupScore (f h) (swapFamily p g a b h) =
      ∑ h : Coord, groupScore (f h) (swapFamily p g a b h) :=
    Finset.add_sum_erase Finset.univ (fun h => groupScore (f h) (swapFamily p g a b h))
      (Finset.mem_univ g)
  have h2 : groupScore (f g) (p g) + ∑ h ∈ Finset.univ.erase g, groupScore (f h) (p h) =
      ∑ h : Coord, groupScore (f h) (p h) :=
    Finset.add_sum_erase Finset.univ (fun h => groupScore (f h) (p h)) (Finset.mem_univ g)
  have rest : ∑ h ∈ Finset.univ.erase g, groupScore (f h) (swapFamily p g a b h) =
      ∑ h ∈ Finset.univ.erase g, groupScore (f h) (p h) := by
    apply Finset.sum_congr rfl
    intro h hh
    have ne : h ≠ g := (Finset.mem_erase.mp hh).1
    simp [swapFamily, ne]
  have at_g : swapFamily p g a b g = (Equiv.swap a b).trans (p g) := by simp [swapFamily]
  have sw := groupScore_swap (f g) (p g) hab
  rw [← h1, ← h2, rest, at_g]
  omega

/-- Minimize frequencies first and incidence second over permutations that
fix every label below the per-group start. -/
theorem exists_sorted_lex (M : IncidenceSystem) (f : Coord → Fin 6 → ℕ) (starts : Coord → ℕ)
    (sym : ∀ a b : Fin 6, M 1 b a = M 0 a b) :
    ∃ p : LabelPerms, FixesPrefixes starts p ∧
      (∀ (g : Coord) (a b : Fin 6), starts g ≤ a.val → a < b → f g (p g a) ≤ f g (p g b)) ∧
      ∀ (g : Coord) (a b : Fin 6), starts g ≤ a.val → a < b → f g (p g a) = f g (p g b) →
        firstDifferenceOrder (pullIncidence M p g) a b := by
  classical
  let P (n : ℕ) := ∃ p : LabelPerms, FixesPrefixes starts p ∧ fullObjective f M p = n
  have found : ∃ n, P n := ⟨_, fun _ => Equiv.refl _, fun _ _ _ => rfl, rfl⟩
  obtain ⟨p, fix, hp⟩ := Nat.find_spec found
  have minimal (q : LabelPerms) (hq : FixesPrefixes starts q) :
      fullObjective f M p ≤ fullObjective f M q := by
    rw [hp]
    exact Nat.find_min' found ⟨q, hq, rfl⟩
  have swapObj (g : Coord) (a b : Fin 6) (ha : starts g ≤ a.val) (ab : a < b) :
      fullObjective f M p ≤ fullObjective f M (swapFamily p g a b) :=
    minimal _ (swapFamily_fixes fix g a b ha (ha.trans (Nat.le_of_lt ab)))
  refine ⟨p, fix, ?_, ?_⟩
  · intro g a b ha ab
    by_contra hlt
    push Not at hlt
    have hs := swapObj g a b ha ab
    have he := degreeScore_swap f p g ab
    have hk : 0 < b.val - a.val := by have : a.val < b.val := ab; omega
    have hm : (b.val - a.val) * f g (p g b) < (b.val - a.val) * f g (p g a) :=
      Nat.mul_lt_mul_of_pos_left hlt hk
    have hb2 := incidenceObjective_lt (pullIncidence M (swapFamily p g a b))
    have drop : degreeScore f (swapFamily p g a b) < degreeScore f p := by omega
    have : degreeScore f (swapFamily p g a b) * objectiveBase + objectiveBase ≤
        degreeScore f p * objectiveBase := by
      have := Nat.mul_le_mul_right objectiveBase (Nat.succ_le_of_lt drop)
      rw [Nat.succ_mul] at this
      exact this
    unfold fullObjective at hs
    omega
  · intro g a b ha ab heq k before left
    cases e : pullIncidence M p g b k
    · exfalso
      have hs := swapObj g a b ha ab
      have he := degreeScore_swap f p g ab
      rw [heq] at he
      have same : degreeScore f (swapFamily p g a b) = degreeScore f p := by omega
      have drop := incidenceObjective_swap_drop M p sym g a b k ab before left e
      unfold fullObjective at hs
      rw [same] at hs
      omega
    · rfl

theorem fixes_ge {starts : Coord → ℕ} {p : LabelPerms} (hp : FixesPrefixes starts p)
    (g : Coord) (a : Fin 6) (ha : starts g ≤ a.val) : starts g ≤ (p g a).val := by
  by_contra h
  push Not at h
  have e := hp g (p g a) h
  have e' := (p g).injective e
  rw [e'] at h
  omega

/-- The sorted relabeling of a design, with all transported facts. -/
theorem sort_normalize {D : Design 6} (lin : Linear D) (sat : Saturated D) (starts : Coord → ℕ) :
    ∃ p : LabelPerms, FixesPrefixes starts p ∧
      Linear (renameDesign (Equiv.refl _) (fun g => (p g).symm) D) ∧
      Saturated (renameDesign (Equiv.refl _) (fun g => (p g).symm) D) ∧
      (renameDesign (Equiv.refl _) (fun g => (p g).symm) D).card = D.card ∧
      (∀ (g : Coord) (a : Fin 6),
        freq (renameDesign (Equiv.refl _) (fun g => (p g).symm) D) (g, a) = freq D (g, p g a)) ∧
      (∀ (g h : Coord) (a b : Fin 6),
        Used (renameDesign (Equiv.refl _) (fun g => (p g).symm) D) (g, a) (h, b) ↔
          Used D (g, p g a) (h, p h b)) ∧
      (∀ w ∈ D, (∀ g, (w g).val < starts g) →
        w ∈ renameDesign (Equiv.refl _) (fun g => (p g).symm) D) ∧
      (∀ (g : Coord) (a b : Fin 6), starts g ≤ a.val → a < b →
        freq (renameDesign (Equiv.refl _) (fun g => (p g).symm) D) (g, a) ≤
          freq (renameDesign (Equiv.refl _) (fun g => (p g).symm) D) (g, b)) ∧
      ∀ (g : Coord) (a b : Fin 6), starts g ≤ a.val → a < b →
        freq (renameDesign (Equiv.refl _) (fun g => (p g).symm) D) (g, a) =
          freq (renameDesign (Equiv.refl _) (fun g => (p g).symm) D) (g, b) →
        firstDifferenceOrder
          (geometricIncidence (renameDesign (Equiv.refl _) (fun g => (p g).symm) D) g) a b := by
  obtain ⟨p, fix, sorted, lexed⟩ := exists_sorted_lex (geometricIncidence D)
    (fun g c => freq D (g, c)) starts (geometricIncidence_transpose D)
  let lab : Coord → Fin 6 ≃ Fin 6 := fun g => (p g).symm
  have hfreq (g : Coord) (a : Fin 6) :
      freq (renameDesign (Equiv.refl _) lab D) (g, a) = freq D (g, p g a) := by
    have := rename_freq (Equiv.refl _) lab D g (p g a)
    simpa [lab] using this
  have hused (g h : Coord) (a b : Fin 6) :
      Used (renameDesign (Equiv.refl _) lab D) (g, a) (h, b) ↔ Used D (g, p g a) (h, p h b) := by
    have := rename_used (Equiv.refl _) lab D g h (p g a) (p h b)
    simpa [lab] using this
  refine ⟨p, fix, renameDesign_linear lin _ _, renameDesign_saturated sat _ _,
    renameDesign_card _ _ _, hfreq, hused, ?_, ?_, ?_⟩
  · intro w hw hs
    have e : renameWords (Equiv.refl _) lab w = w := by
      funext g
      change (p g).symm (w g) = w g
      rw [Equiv.symm_apply_eq]
      exact (fix g (w g) (hs g)).symm
    rw [← e]
    exact rename_mem hw
  · intro g a b ha ab
    rw [hfreq, hfreq]
    exact sorted g a b ha ab
  · intro g a b ha ab heq
    rw [hfreq, hfreq] at heq
    have e : geometricIncidence (renameDesign (Equiv.refl _) lab D) g =
        pullIncidence (geometricIncidence D) p g := by
      funext a' b'
      exact geometricIncidence_relabel D p g a' b'
    rw [e]
    exact lexed g a b ha ab heq

#print axioms rename_used
#print axioms symNoOverlap_rename
#print axioms exists_perm_four
#print axioms exists_coord_perm3
#print axioms exists_sorted_lex
#print axioms sort_normalize

end LatinGap.PairEncoding.Families
