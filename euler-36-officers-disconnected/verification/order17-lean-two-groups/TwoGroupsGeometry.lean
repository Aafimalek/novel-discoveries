import TwoGroupsCNF

/-!
# Two-groups family: geometry to one of the nine corrected CNFs

Normalization (written argument of `order17-exact/two-groups-*-profile`, made
formal here).  Let `x, y` be an unused pair of degree-two labels with a common
used neighbour `a` in group `k` and `b` in group `l`, and suppose no unused pair
of degree-two labels has two common used neighbours in one group.

* Rename the groups so that `x` is in group 0, `y` in group 1, `k = 2`, `l = 3`.
* Order the two words through `x` (and the two through `y`) so that the first
  one carries `a`.  The common neighbour `b` lies in one `x`-word and one
  `y`-word, and not in both first words (they would share `a` and `b`, so by
  linearity they would be one word through `x` and `y`).  The other three
  positions are the diagrams `same` (first `x`, second `y`), `cross1` (second
  `x`, first `y`) and `cross2` (second `x`, second `y`).
* Relabel so that the words are `0000, 0111` and `Diag.y1, Diag.y2`, `x = (0,0)`,
  `y = (1,2)`.  The other `y`-label in group 2 or 3 is never an `x`-label:
  that would be a second common neighbour in that group.
* Sort the free labels `3, 4, 5` of every group (`sort_normalize`).

The profile then selects the formula: at least four labels of frequency `≥ 3`
in every group gives `highCNF δ`; no four such labels in the group of `x` (or of
`y`, after exchanging `x` and `y`) gives `lowCNF δ .zero`; no four in group `k`
(or `l`, after exchanging them) gives `lowCNF δ .two`.  The words through `x`
are never swapped by a degree order: the dropped anchor-order rows are not
needed.

`twoGroups_geometry_model` is the result: some formula in `twoGroupsFormulas`
has a model.
-/

set_option maxHeartbeats 800000

namespace LatinGap.PairEncoding.Families
open LatinGap LatinGap.PairEncoding Finset

/-! ## The global hypothesis in label-symmetric form -/

/-- No unused pair of degree-two labels has two common used neighbours in one
group. -/
def SymNoTwo (D : Design 6) : Prop :=
  ∀ (x y : Label 6) (k : Coord) (c d : Fin 6), x.1 ≠ y.1 → ¬ Used D x y →
    freq D x = 2 → freq D y = 2 → c ≠ d → Used D x (k, c) → Used D y (k, c) →
    Used D x (k, d) → Used D y (k, d) → False

theorem noTwoOnOneSide_of {D : Design 6} (h : SymNoTwo D) : NoTwoOnOneSide D := by
  intro p k c d low cd o1 o2
  exact h (p.i, p.a) (p.j, p.b) k c d (ne_of_lt p.increasing) low.1 low.2.1 low.2.2 cd
    o1.1 o1.2 o2.1 o2.2

theorem symNoTwo_rename {D : Design 6} (h : SymNoTwo D)
    (idx : Coord ≃ Coord) (lab : Coord → Fin 6 ≃ Fin 6) :
    SymNoTwo (renameDesign idx lab D) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ k c d ne hu hx hy cd u1 v1 u2 v2
  obtain ⟨a', rfl⟩ := (lab i).surjective a
  obtain ⟨b', rfl⟩ := (lab j).surjective b
  obtain ⟨c', rfl⟩ := (lab k).surjective c
  obtain ⟨d', rfl⟩ := (lab k).surjective d
  rw [rename_used] at hu u1 v1 u2 v2
  rw [rename_freq] at hx hy
  exact h (idx i, a') (idx j, b') (idx k) c' d' (fun e => ne (idx.injective e)) hu hx hy
    (fun e => cd (by rw [e])) u1 v1 u2 v2

theorem noThreeLow_rename {D : Design 6} {idx : Coord ≃ Coord} {lab : Coord → Fin 6 ≃ Fin 6}
    {g : Coord} (h : NoThreeLow D (idx g)) : NoThreeLow (renameDesign idx lab D) g := by
  intro a b c ab ac bc
  obtain ⟨a', rfl⟩ := (lab g).surjective a
  obtain ⟨b', rfl⟩ := (lab g).surjective b
  obtain ⟨c', rfl⟩ := (lab g).surjective c
  rw [rename_freq, rename_freq, rename_freq]
  exact h a' b' c' (fun e => ab (by rw [e])) (fun e => ac (by rw [e])) (fun e => bc (by rw [e]))

theorem noFourHigh_rename {D : Design 6} {idx : Coord ≃ Coord} {lab : Coord → Fin 6 ≃ Fin 6}
    {g : Coord} (h : NoFourHigh D (idx g)) : NoFourHigh (renameDesign idx lab D) g := by
  intro a b c d ab ac ad bc bd cd
  obtain ⟨a', rfl⟩ := (lab g).surjective a
  obtain ⟨b', rfl⟩ := (lab g).surjective b
  obtain ⟨c', rfl⟩ := (lab g).surjective c
  obtain ⟨d', rfl⟩ := (lab g).surjective d
  rw [rename_freq, rename_freq, rename_freq, rename_freq]
  exact h a' b' c' d' (fun e => ab (by rw [e])) (fun e => ac (by rw [e]))
    (fun e => ad (by rw [e])) (fun e => bc (by rw [e])) (fun e => bd (by rw [e]))
    (fun e => cd (by rw [e]))

/-! ## Counting forms of the profile hypotheses -/

private theorem card_three_out : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
    (univ.filter fun z : Fin 6 => z ≠ a ∧ z ≠ b ∧ z ≠ c).card = 3 := by decide

private theorem card_four_out' : ∀ a b c d : Fin 6,
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) →
    (univ.filter fun z : Fin 6 => z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d).card = 2 := by decide +kernel

private theorem card_four_out (a b c d : Fin 6) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (univ.filter fun z : Fin 6 => z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d).card = 2 :=
  card_four_out' a b c d ⟨ab, ac, ad, bc, bd, cd⟩

/-- At least four labels of frequency at least three: no three degree-two labels. -/
theorem noThreeLow_of_card {D : Design 6} {g : Coord}
    (h : 4 ≤ (univ.filter fun c : Fin 6 => 3 ≤ freq D (g, c)).card) : NoThreeLow D g := by
  intro a b c ab ac bc
  by_contra hn
  simp only [not_or, not_le] at hn
  obtain ⟨ha, hb, hc⟩ := hn
  have sub : (univ.filter fun z : Fin 6 => 3 ≤ freq D (g, z)) ⊆
      univ.filter fun z : Fin 6 => z ≠ a ∧ z ≠ b ∧ z ≠ c := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> omega
  have := card_le_card sub
  rw [card_three_out a b c ab ac bc] at this
  omega

/-- At least three degree-two labels: no four labels of frequency at least three. -/
theorem noFourHigh_of_card {D : Design 6} {g : Coord}
    (h : 3 ≤ (univ.filter fun c : Fin 6 => freq D (g, c) = 2).card) : NoFourHigh D g := by
  intro a b c d ab ac ad bc bd cd
  by_contra hn
  simp only [not_or, not_lt] at hn
  obtain ⟨ha, hb, hc, hd⟩ := hn
  have sub : (univ.filter fun z : Fin 6 => freq D (g, z) = 2) ⊆
      univ.filter fun z : Fin 6 => z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> omega
  have := card_le_card sub
  rw [card_four_out a b c d ab ac ad bc bd cd] at this
  omega

/-! ## The normalized shape -/

structure TwoShape (δ : Diag) (E : Design 6) : Prop where
  lin : Linear E
  sat : Saturated E
  card : E.card = 17
  min : ∀ x : Label 6, 2 ≤ freq E x
  ov : SymNoTwo E
  x2 : freq E (0, 0) = 2
  y2 : freq E (1, 2) = 2
  xy : ¬ Used E (0, 0) (1, 2)
  w0 : decimalWord 0 ∈ E
  w1 : decimalWord 111 ∈ E
  w2 : decimalWord δ.y1 ∈ E
  w3 : decimalWord δ.y2 ∈ E

/-- A frequency-two label lies in exactly the two given distinct words. -/
theorem only_two {E : Design 6} {x : Label 6} (hx : freq E x = 2) {u v : Word 6} (ne : u ≠ v)
    (hu : u ∈ E) (hv : v ∈ E) (hux : u x.1 = x.2) (hvx : v x.1 = x.2) :
    ∀ w ∈ E, w x.1 = x.2 → w = u ∨ w = v := by
  intro w hw hwx
  obtain ⟨u', v', _, _, _, _, _, all⟩ := two_words hx
  rcases all u hu hux with rfl | rfl <;> rcases all v hv hvx with rfl | rfl <;>
    rcases all w hw hwx with rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl ne

theorem diag_facts : ∀ δ : Diag,
    decimalWord δ.y1 ≠ decimalWord δ.y2 ∧ (decimalWord δ.y1 1).val = 2 ∧
    (decimalWord δ.y2 1).val = 2 ∧ (decimalWord δ.y1 2).val < 3 ∧ (decimalWord δ.y2 2).val < 3 ∧
    (decimalWord δ.y1 3).val < 3 ∧ (decimalWord δ.y2 3).val < 3 ∧
    (∀ g, (decimalWord δ.y1 g).val < δ.starts g) ∧ (∀ g, (decimalWord δ.y2 g).val < δ.starts g) := by
  intro δ
  cases δ <;> decide

theorem TwoShape.rect {δ : Diag} {E : Design 6} (h : TwoShape δ E) :
    ∀ c d : Fin 6, 3 ≤ c.val → 3 ≤ d.val → Used E (2, c) (3, d) := by
  obtain ⟨dne, d1, d2, a2, b2, a3, b3, -, -⟩ := diag_facts δ
  have xall := only_two (x := (0, 0)) h.x2 (u := decimalWord 0) (v := decimalWord 111)
    (by decide) h.w0 h.w1 (by decide) (by decide)
  have yall := only_two (x := (1, 2)) h.y2 dne h.w2 h.w3 (Fin.ext d1) (Fin.ext d2)
  have notX (g : Coord) (hg : g = 2 ∨ g = 3) (e : Fin 6) (he : 3 ≤ e.val) :
      ¬ Used E (0, 0) (g, e) := by
    intro hU
    rcases used_of_two xall hU with rfl | rfl <;> rcases hg with rfl | rfl <;> revert he <;> decide
  have notY (g : Coord) (hg : g = 2 ∨ g = 3) (e : Fin 6) (he : 3 ≤ e.val) :
      ¬ Used E (1, 2) (g, e) := by
    intro hU
    rcases used_of_two yall hU with rfl | rfl <;> rcases hg with rfl | rfl <;> omega
  intro c d hc hd
  apply candidate_rectangle h.sat (x := (0, 0)) (y := (1, 2)) (j := 2) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.xy
  · exact (mem_candidates (by decide) (by decide)).2
      ⟨notX 2 (.inl rfl) c hc, notY 2 (.inl rfl) c hc⟩
  · exact (mem_candidates (by decide) (by decide)).2
      ⟨notX 3 (.inr rfl) d hd, notY 3 (.inr rfl) d hd⟩

theorem TwoShape.high2 {δ : Diag} {E : Design 6} (h : TwoShape δ E) (c : Fin 6) (hc : 3 ≤ c.val) :
    3 ≤ freq E (2, c) := by
  have hne : (2, c).1 ≠ (3 : Coord) := (by decide : (2 : Coord) ≠ 3)
  rw [← card_neighbors h.lin hne]
  have sub : ({3, 4, 5} : Finset (Fin 6)) ⊆ neighbors E (2, c) 3 := by
    intro e he
    rw [mem_neighbors hne]
    apply h.rect c e hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide
  exact le_trans (by decide) (Finset.card_le_card sub)

theorem TwoShape.high3 {δ : Diag} {E : Design 6} (h : TwoShape δ E) (d : Fin 6) (hd : 3 ≤ d.val) :
    3 ≤ freq E (3, d) := by
  have hne : (3, d).1 ≠ (2 : Coord) := (by decide : (3 : Coord) ≠ 2)
  rw [← card_neighbors h.lin hne]
  have sub : ({3, 4, 5} : Finset (Fin 6)) ⊆ neighbors E (3, d) 2 := by
    intro e he
    rw [mem_neighbors hne]
    apply used_symm
    apply h.rect e d _ hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide
  exact le_trans (by decide) (Finset.card_le_card sub)

/-! ## Building the shape from an explicit renaming -/

theorem two_shape_of_rename {D : Design 6} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x) (ov : SymNoTwo D)
    (σ : Equiv.Perm Coord) (lab : Coord → Fin 6 ≃ Fin 6) (δ : Diag) (x y : Label 6)
    (hσ0 : σ 0 = x.1) (hσ1 : σ 1 = y.1) (fx : freq D x = 2) (fy : freq D y = 2)
    (unused : ¬ Used D x y) (lx : lab 0 x.2 = 0) (ly : lab 1 y.2 = 2)
    (u1 u2 y1 y2 : Word 6) (h1 : u1 ∈ D) (h2 : u2 ∈ D) (h3 : y1 ∈ D) (h4 : y2 ∈ D)
    (e1 : renameWords σ lab u1 = decimalWord 0) (e2 : renameWords σ lab u2 = decimalWord 111)
    (e3 : renameWords σ lab y1 = decimalWord δ.y1) (e4 : renameWords σ lab y2 = decimalWord δ.y2) :
    TwoShape δ (renameDesign σ lab D) := by
  have img {w : Word 6} {n : ℕ} (hw : w ∈ D) (e : renameWords σ lab w = decimalWord n) :
      decimalWord n ∈ renameDesign σ lab D := e ▸ rename_mem hw
  refine ⟨renameDesign_linear lin σ lab, renameDesign_saturated sat σ lab,
    (renameDesign_card σ lab D).trans size, rename_min min σ lab, symNoTwo_rename ov σ lab,
    ?_, ?_, ?_, img h1 e1, img h2 e2, img h3 e3, img h4 e4⟩
  · have h := rename_freq σ lab D 0 x.2
    rw [lx, hσ0, fx] at h
    exact h
  · have h := rename_freq σ lab D 1 y.2
    rw [ly, hσ1, fy] at h
    exact h
  · intro hU
    have h := (rename_used σ lab D 0 1 x.2 y.2).1 (by rw [lx, ly]; exact hU)
    rw [hσ0, hσ1] at h
    exact unused h

theorem coord_last (σ : Equiv.Perm Coord) {l : Coord} (h0 : σ 0 ≠ l) (h1 : σ 1 ≠ l)
    (h2 : σ 2 ≠ l) : σ 3 = l := by
  have n0 : σ.symm l ≠ 0 := fun e => h0 (by rw [← e, Equiv.apply_symm_apply])
  have n1 : σ.symm l ≠ 1 := fun e => h1 (by rw [← e, Equiv.apply_symm_apply])
  have n2 : σ.symm l ≠ 2 := fun e => h2 (by rw [← e, Equiv.apply_symm_apply])
  have t : σ.symm l = 3 := by
    revert n0 n1 n2
    generalize σ.symm l = t
    revert t
    decide
  rw [← t, Equiv.apply_symm_apply]

/-- **Normalization.** -/
theorem two_shape_exists {D : Design 6} (lin : Linear D) (sat : Saturated D) (size : D.card = 17)
    (min : ∀ x : Label 6, 2 ≤ freq D x) (ov : SymNoTwo D) (x y : Label 6) (k l : Coord)
    (a b : Fin 6) (hxy : x.1 ≠ y.1) (unused : ¬ Used D x y) (fx : freq D x = 2)
    (fy : freq D y = 2) (kl : k ≠ l) (xk : x.1 ≠ k) (xl : x.1 ≠ l) (yk : y.1 ≠ k) (yl : y.1 ≠ l)
    (ha : Used D x (k, a) ∧ Used D y (k, a)) (hb : Used D x (l, b) ∧ Used D y (l, b)) :
    ∃ (δ : Diag) (σ : Equiv.Perm Coord) (lab : Coord → Fin 6 ≃ Fin 6),
      σ 0 = x.1 ∧ σ 1 = y.1 ∧ σ 2 = k ∧ σ 3 = l ∧ TwoShape δ (renameDesign σ lab D) := by
  obtain ⟨i, xa⟩ := x
  obtain ⟨j, yb⟩ := y
  change i ≠ j at hxy
  change i ≠ k at xk
  change i ≠ l at xl
  change j ≠ k at yk
  change j ≠ l at yl
  -- the first word through each of `x`, `y` carries `a`
  have pick (z : Label 6) (fz : freq D z = 2) (hz : Used D z (k, a)) :
      ∃ w1 w2 : Word 6, w1 ≠ w2 ∧ w1 ∈ D ∧ w2 ∈ D ∧ w1 z.1 = z.2 ∧ w2 z.1 = z.2 ∧
        (∀ w ∈ D, w z.1 = z.2 → w = w1 ∨ w = w2) ∧ w1 k = a := by
    obtain ⟨u, v, ne, hu, hv, hui, hvi, hall⟩ := two_words fz
    rcases used_of_two hall hz with e | e
    · exact ⟨u, v, ne, hu, hv, hui, hvi, hall, e.symm⟩
    · exact ⟨v, u, ne.symm, hv, hu, hvi, hui, fun w hw hwi => (hall w hw hwi).symm, e.symm⟩
  obtain ⟨u1, u2, une, hu1, hu2, hu1i, hu2i, uall, hu1k⟩ := pick (i, xa) fx ha.1
  obtain ⟨y1, y2, yne, hy1, hy2, hy1j, hy2j, yall, hy1k⟩ := pick (j, yb) fy ha.2
  change u1 i = xa at hu1i
  change u2 i = xa at hu2i
  change y1 j = yb at hy1j
  change y2 j = yb at hy2j
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_coord_perm3 i j k hxy xk yk
  have hσ3 : σ 3 = l := coord_last σ (by rw [hσ0]; exact xl) (by rw [hσ1]; exact yl)
    (by rw [hσ2]; exact kl)
  -- neighbours through the words
  have ux (w : Word 6) (hw : w ∈ D) (hwi : w i = xa) (g : Coord) (ig : i ≠ g) :
      Used D (i, xa) (g, w g) := by
    have := used_of_word hw ig
    rwa [hwi] at this
  have uy (w : Word 6) (hw : w ∈ D) (hwj : w j = yb) (g : Coord) (jg : j ≠ g) :
      Used D (j, yb) (g, w g) := by
    have := used_of_word hw jg
    rwa [hwj] at this
  -- a second common neighbour in one group is excluded
  have second (g : Coord) (ig : i ≠ g) (jg : j ≠ g) (c : Fin 6)
      (hc : Used D (i, xa) (g, c) ∧ Used D (j, yb) (g, c)) (u w : Word 6) (hu : u ∈ D)
      (hui : u i = xa) (hw : w ∈ D) (hwj : w j = yb) (e : u g = w g) (ne : u g ≠ c) : False :=
    ov (i, xa) (j, yb) g (u g) c hxy unused fx fy ne (ux u hu hui g ig)
      (by rw [e]; exact uy w hw hwj g jg) hc.1 hc.2
  have hy1i : y1 i ≠ xa := fun e => unused ⟨hxy, y1, hy1, e, hy1j⟩
  have hy2i : y2 i ≠ xa := fun e => unused ⟨hxy, y2, hy2, e, hy2j⟩
  have hyi : y1 i ≠ y2 i := lin_sep lin hy1 hy2 yne (Ne.symm hxy) (hy1j.trans hy2j.symm)
  have hu1j : u1 j ≠ yb := fun e => unused ⟨hxy, u1, hu1, hu1i, e⟩
  have hu2j : u2 j ≠ yb := fun e => unused ⟨hxy, u2, hu2, hu2i, e⟩
  have huj : u1 j ≠ u2 j := lin_sep lin hu1 hu2 une hxy (hu1i.trans hu2i.symm)
  have huk : u1 k ≠ u2 k := lin_sep lin hu1 hu2 une xk (hu1i.trans hu2i.symm)
  have hyk : y1 k ≠ y2 k := lin_sep lin hy1 hy2 yne yk (hy1j.trans hy2j.symm)
  have hul : u1 l ≠ u2 l := lin_sep lin hu1 hu2 une xl (hu1i.trans hu2i.symm)
  have hyl : y1 l ≠ y2 l := lin_sep lin hy1 hy2 yne yl (hy1j.trans hy2j.symm)
  have hk12 : u1 k ≠ y2 k := by rw [hu1k, ← hy1k]; exact hyk
  have hk22 : u2 k ≠ y2 k := fun e =>
    second k xk yk a ha u2 y2 hu2 hu2i hy2 hy2j e (by rw [← hu1k]; exact huk.symm)
  obtain ⟨L0, l0a, l0y1, l0y2⟩ := exists_perm_three xa (y1 i) (y2 i) hy1i.symm hy2i.symm hyi
  obtain ⟨L1, l1u1, l1u2, l1b⟩ := exists_perm_three (u1 j) (u2 j) yb huj hu1j hu2j
  obtain ⟨L2, l2u1, l2u2, l2y2⟩ := exists_perm_three (u1 k) (u2 k) (y2 k) huk hk12 hk22
  have l2y1 : L2 (y1 k) = 0 := by rw [hy1k, ← hu1k, l2u1]
  -- the position of `b`
  have ub := used_of_two uall hb.1
  have yb' := used_of_two yall hb.2
  -- generic assembly for a chosen group-3 permutation
  have build (δ : Diag) (L3 : Fin 6 ≃ Fin 6)
      (c1 : ∀ g, (![L0, L1, L2, L3] g) (u1 (σ g)) = decimalWord 0 g)
      (c2 : ∀ g, (![L0, L1, L2, L3] g) (u2 (σ g)) = decimalWord 111 g)
      (c3 : ∀ g, (![L0, L1, L2, L3] g) (y1 (σ g)) = decimalWord δ.y1 g)
      (c4 : ∀ g, (![L0, L1, L2, L3] g) (y2 (σ g)) = decimalWord δ.y2 g) :
      ∃ (δ : Diag) (σ : Equiv.Perm Coord) (lab : Coord → Fin 6 ≃ Fin 6),
        σ 0 = i ∧ σ 1 = j ∧ σ 2 = k ∧ σ 3 = l ∧ TwoShape δ (renameDesign σ lab D) :=
    ⟨δ, σ, ![L0, L1, L2, L3], hσ0, hσ1, hσ2, hσ3,
      two_shape_of_rename lin sat size min ov σ ![L0, L1, L2, L3] δ (i, xa) (j, yb) hσ0 hσ1 fx fy
        unused l0a l1b u1 u2 y1 y2 hu1 hu2 hy1 hy2 (funext c1) (funext c2) (funext c3)
        (funext c4)⟩
  rcases ub with eb1 | eb2 <;> rcases yb' with fb1 | fb2
  · -- `b` in both first words: they share `a` and `b`
    exfalso
    have e : u1 = y1 := lin hu1 hy1 kl (hu1k.trans hy1k.symm) (eb1.symm.trans fb1)
    exact unused ⟨hxy, u1, hu1, hu1i, by rw [e]; exact hy1j⟩
  · -- same: `b` in the first `x`-word and the second `y`-word
    have h31 : u1 l ≠ y1 l := by rw [← eb1, fb2]; exact hyl.symm
    have h32 : u2 l ≠ y1 l := fun e =>
      second l xl yl b hb u2 y1 hu2 hu2i hy1 hy1j e (by rw [eb1]; exact hul.symm)
    obtain ⟨L3, l3u1, l3u2, l3y1⟩ := exists_perm_three (u1 l) (u2 l) (y1 l) hul h31 h32
    have l3y2 : L3 (y2 l) = 0 := by rw [← fb2, eb1, l3u1]
    have lab0 : (![L0, L1, L2, L3] : Coord → Fin 6 ≃ Fin 6) 0 = L0 := rfl
    have lab1 : (![L0, L1, L2, L3] : Coord → Fin 6 ≃ Fin 6) 1 = L1 := rfl
    have lab2 : (![L0, L1, L2, L3] : Coord → Fin 6 ≃ Fin 6) 2 = L2 := rfl
    have lab3 : (![L0, L1, L2, L3] : Coord → Fin 6 ≃ Fin 6) 3 = L3 := rfl
    exact build .same L3
      (forall_coord (by rw [lab0, hσ0, hu1i, l0a]; decide) (by rw [lab1, hσ1, l1u1]; decide)
        (by rw [lab2, hσ2, l2u1]; decide) (by rw [lab3, hσ3, l3u1]; decide))
      (forall_coord (by rw [lab0, hσ0, hu2i, l0a]; decide) (by rw [lab1, hσ1, l1u2]; decide)
        (by rw [lab2, hσ2, l2u2]; decide) (by rw [lab3, hσ3, l3u2]; decide))
      (forall_coord (by rw [lab0, hσ0, l0y1]; decide) (by rw [lab1, hσ1, hy1j, l1b]; decide)
        (by rw [lab2, hσ2, l2y1]; decide) (by rw [lab3, hσ3, l3y1]; decide))
      (forall_coord (by rw [lab0, hσ0, l0y2]; decide) (by rw [lab1, hσ1, hy2j, l1b]; decide)
        (by rw [lab2, hσ2, l2y2]; decide) (by rw [lab3, hσ3, l3y2]; decide))
  · -- cross1: `b` in the second `x`-word and the first `y`-word
    have h31 : u1 l ≠ y2 l := fun e =>
      second l xl yl b hb u1 y2 hu1 hu1i hy2 hy2j e (by rw [eb2]; exact hul)
    have h32 : u2 l ≠ y2 l := by rw [← eb2, fb1]; exact hyl
    obtain ⟨L3, l3u1, l3u2, l3y2⟩ := exists_perm_three (u1 l) (u2 l) (y2 l) hul h31 h32
    have l3y1 : L3 (y1 l) = 1 := by rw [← fb1, eb2, l3u2]
    have lab0 : (![L0, L1, L2, L3] : Coord → Fin 6 ≃ Fin 6) 0 = L0 := rfl
    have lab1 : (![L0, L1, L2, L3] : Coord → Fin 6 ≃ Fin 6) 1 = L1 := rfl
    have lab2 : (![L0, L1, L2, L3] : Coord → Fin 6 ≃ Fin 6) 2 = L2 := rfl
    have lab3 : (![L0, L1, L2, L3] : Coord → Fin 6 ≃ Fin 6) 3 = L3 := rfl
    exact build .cross1 L3
      (forall_coord (by rw [lab0, hσ0, hu1i, l0a]; decide) (by rw [lab1, hσ1, l1u1]; decide)
        (by rw [lab2, hσ2, l2u1]; decide) (by rw [lab3, hσ3, l3u1]; decide))
      (forall_coord (by rw [lab0, hσ0, hu2i, l0a]; decide) (by rw [lab1, hσ1, l1u2]; decide)
        (by rw [lab2, hσ2, l2u2]; decide) (by rw [lab3, hσ3, l3u2]; decide))
      (forall_coord (by rw [lab0, hσ0, l0y1]; decide) (by rw [lab1, hσ1, hy1j, l1b]; decide)
        (by rw [lab2, hσ2, l2y1]; decide) (by rw [lab3, hσ3, l3y1]; decide))
      (forall_coord (by rw [lab0, hσ0, l0y2]; decide) (by rw [lab1, hσ1, hy2j, l1b]; decide)
        (by rw [lab2, hσ2, l2y2]; decide) (by rw [lab3, hσ3, l3y2]; decide))
  · -- cross2: `b` in the second `x`-word and the second `y`-word
    have h31 : u1 l ≠ y1 l := fun e =>
      second l xl yl b hb u1 y1 hu1 hu1i hy1 hy1j e (by rw [eb2]; exact hul)
    have h32 : u2 l ≠ y1 l := by rw [← eb2, fb2]; exact hyl.symm
    obtain ⟨L3, l3u1, l3u2, l3y1⟩ := exists_perm_three (u1 l) (u2 l) (y1 l) hul h31 h32
    have l3y2 : L3 (y2 l) = 1 := by rw [← fb2, eb2, l3u2]
    have lab0 : (![L0, L1, L2, L3] : Coord → Fin 6 ≃ Fin 6) 0 = L0 := rfl
    have lab1 : (![L0, L1, L2, L3] : Coord → Fin 6 ≃ Fin 6) 1 = L1 := rfl
    have lab2 : (![L0, L1, L2, L3] : Coord → Fin 6 ≃ Fin 6) 2 = L2 := rfl
    have lab3 : (![L0, L1, L2, L3] : Coord → Fin 6 ≃ Fin 6) 3 = L3 := rfl
    exact build .cross2 L3
      (forall_coord (by rw [lab0, hσ0, hu1i, l0a]; decide) (by rw [lab1, hσ1, l1u1]; decide)
        (by rw [lab2, hσ2, l2u1]; decide) (by rw [lab3, hσ3, l3u1]; decide))
      (forall_coord (by rw [lab0, hσ0, hu2i, l0a]; decide) (by rw [lab1, hσ1, l1u2]; decide)
        (by rw [lab2, hσ2, l2u2]; decide) (by rw [lab3, hσ3, l3u2]; decide))
      (forall_coord (by rw [lab0, hσ0, l0y1]; decide) (by rw [lab1, hσ1, hy1j, l1b]; decide)
        (by rw [lab2, hσ2, l2y1]; decide) (by rw [lab3, hσ3, l3y1]; decide))
      (forall_coord (by rw [lab0, hσ0, l0y2]; decide) (by rw [lab1, hσ1, hy2j, l1b]; decide)
        (by rw [lab2, hσ2, l2y2]; decide) (by rw [lab3, hσ3, l3y2]; decide))

/-! ## Sorting the free labels -/

theorem two_sorted {δ : Diag} {E : Design 6} (hE : TwoShape δ E) :
    ∃ G : Design 6, TwoShape δ G ∧
      (∀ (g : Coord) (a b : Fin 6), 3 ≤ a.val → a < b → freq G (g, a) ≤ freq G (g, b)) ∧
      (∀ (g : Coord) (a b : Fin 6), 3 ≤ a.val → a < b → freq G (g, a) = freq G (g, b) →
        firstDifferenceOrder (geometricIncidence G g) a b) ∧
      (∀ g, NoThreeLow E g → NoThreeLow G g) ∧ (∀ g, NoFourHigh E g → NoFourHigh G g) := by
  obtain ⟨p, fix, lin, sat, card, hfreq, hused, hwords, sorted, lexed⟩ :=
    sort_normalize hE.lin hE.sat δ.starts
  have st := Diag.starts_eq δ
  obtain ⟨-, -, -, -, -, -, -, k1, k2⟩ := diag_facts δ
  have pf (g : Coord) (a : Fin 6) (h : a.val < 3) : p g a = a := fix g a (by rw [st g]; exact h)
  have keep (w : Word 6) (hw : w ∈ E) (h : ∀ g, (w g).val < δ.starts g) := hwords w hw h
  refine ⟨_, ⟨lin, sat, card.trans hE.card, ?_, symNoTwo_rename hE.ov _ _, ?_, ?_, ?_,
    keep _ hE.w0 (fun g => by rw [st g]; revert g; decide),
    keep _ hE.w1 (fun g => by rw [st g]; revert g; decide), keep _ hE.w2 k1, keep _ hE.w3 k2⟩,
    fun g a b ha ab => sorted g a b (by rw [st g]; exact ha) ab,
    fun g a b ha ab => lexed g a b (by rw [st g]; exact ha) ab,
    fun g h => noThreeLow_rename (idx := Equiv.refl _) h,
    fun g h => noFourHigh_rename (idx := Equiv.refl _) h⟩
  · rintro ⟨g, a⟩
    rw [hfreq]
    exact hE.min _
  · rw [hfreq, pf 0 0 (by decide)]
    exact hE.x2
  · rw [hfreq, pf 1 2 (by decide)]
    exact hE.y2
  · rw [hused, pf 0 0 (by decide), pf 1 2 (by decide)]
    exact hE.xy

/-! ## Case units -/

theorem twoWordPins_holds {δ : Diag} {G : Design 6} (hG : TwoShape δ G) (v : ℕ → Bool)
    (core : ∀ x : Var 6, v (varNumber x) = (encode G).eval x)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) :
    ∀ c ∈ twoWordPins δ, NumberedHolds v c := by
  have hP (p : PairKey 6) : v (pairNumber p) = (encode G).pair p := core (.pair p)
  have hW (w : Word 6) : v (wordNumber w) = (encode G).select w := core (.word w)
  intro c hc
  simp only [twoWordPins, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact unit_holds (by have := (degreeThresholdNumber_bounds 1 2 3).1; omega)
      ((deg 1 2 3).trans (decide_eq_false (show ¬ (3 ≤ freq G (1, 2)) by have := hG.y2; omega)))
  · exact unit_holds (by have := (pairNumber_bounds ⟨0, 1, by decide, 0, 2⟩).1; omega)
      ((hP _).trans (pair_false hG.xy))
  · exact wordUnit_of_mem G v hW hG.w2
  · exact wordUnit_of_mem G v hW hG.w3

theorem lowPins_holds {δ : Diag} {G : Design 6} (hG : TwoShape δ G) (v : ℕ → Bool)
    (core : ∀ x : Var 6, v (varNumber x) = (encode G).eval x)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) :
    ∀ c ∈ lowPins δ, NumberedHolds v c := by
  have hP (p : PairKey 6) : v (pairNumber p) = (encode G).pair p := core (.pair p)
  have top : ∀ c ∈ topLabels, 3 ≤ c.val := by decide
  intro c hc
  unfold lowPins at hc
  rcases List.mem_append.mp hc with hc | h4
  rcases List.mem_append.mp hc with hc | h3
  rcases List.mem_append.mp hc with h1 | h2
  · exact twoWordPins_holds hG v core deg c h1
  · obtain ⟨c', hc', h⟩ := List.mem_flatMap.mp h2
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact unit_holds (by have := (pairNumber_bounds ⟨2, 3, by decide, c', d⟩).1; omega)
      ((hP _).trans ((pair_encode G _).2 (hG.rect c' d (top c' hc') (top d hd))))
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h3
    exact unit_holds (by have := (degreeThresholdNumber_bounds 2 c' 3).1; omega)
      ((deg 2 c' 3).trans (decide_eq_true (hG.high2 c' (top c' hc'))))
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h4
    exact unit_holds (by have := (degreeThresholdNumber_bounds 3 d 3).1; omega)
      ((deg 3 d 3).trans (decide_eq_true (hG.high3 d (top d hd))))

/-! ## Models -/

/-- The group that carries at least three degree-two labels. -/
def LowAxis.group : LowAxis → Coord
  | .zero => 0
  | .two => 2

theorem low_model {δ : Diag} {E : Design 6} (hE : TwoShape δ E) (ax : LowAxis)
    (prof : NoFourHigh E ax.group) :
    ∃ v : ℕ → Bool, ∀ c ∈ lowCNF δ ax, NumberedHolds v c := by
  obtain ⟨G, hG, sorted, lexed, -, four⟩ := two_sorted hE
  obtain ⟨v, core, deg, supp, count, excess⟩ := common_model hG.lin hG.sat hG.card hG.min
  have axOK : ∀ c ∈ ax.rows, NumberedHolds v c := by
    cases ax with
    | zero => exact axisZero_holds (four 0 prof) v deg
    | two =>
      refine axisTwo_holds (fun a ha => ?_) v deg
      have h4 := four 2 prof
      by_contra hn
      have hs (c : Fin 6) (hc : 3 ≤ c.val) := hG.high2 c hc
      have ne (c : Fin 6) (hc : 3 ≤ c.val) : a ≠ c := fun e => by rw [e] at ha; omega
      rcases h4 a 3 4 5 (ne 3 (by decide)) (ne 4 (by decide)) (ne 5 (by decide)) (by decide)
        (by decide) (by decide) with h | h | h | h
      · omega
      · have := hs 3 (by decide); omega
      · have := hs 4 (by decide); omega
      · have := hs 5 (by decide); omega
  exact ⟨v, lowCNF_holds hG.lin hG.sat hG.card hG.min δ ax v core deg supp count excess hG.w0
    hG.w1 hG.x2 (lowPins_holds hG v core deg) (noTwoOnOneSide_of hG.ov) sorted lexed axOK⟩

theorem high_model {δ : Diag} {E : Design 6} (hE : TwoShape δ E) (prof : ∀ g, NoThreeLow E g) :
    ∃ v : ℕ → Bool, ∀ c ∈ highCNF δ, NumberedHolds v c := by
  obtain ⟨G, hG, sorted, lexed, three, -⟩ := two_sorted hE
  obtain ⟨v, core, deg, supp, count, excess, highs⟩ :=
    high_common_model hG.lin hG.sat hG.card hG.min (fun g => three g (prof g))
  exact ⟨v, highCNF_holds hG.lin hG.sat hG.card hG.min δ v core deg supp count excess highs
    hG.w0 hG.w1 hG.x2 (twoWordPins_holds hG v core deg) (noTwoOnOneSide_of hG.ov) sorted lexed⟩

/-- The nine corrected two-groups formulas. -/
def twoGroupsFormulas : List (List (List ℤ)) :=
  [highCNF .same, highCNF .cross1, highCNF .cross2,
   lowCNF .same .zero, lowCNF .cross1 .zero, lowCNF .cross2 .zero,
   lowCNF .same .two, lowCNF .cross1 .two, lowCNF .cross2 .two]

theorem highCNF_mem (δ : Diag) : highCNF δ ∈ twoGroupsFormulas := by
  cases δ <;> simp [twoGroupsFormulas]

theorem lowCNF_mem (δ : Diag) (ax : LowAxis) : lowCNF δ ax ∈ twoGroupsFormulas := by
  cases δ <;> cases ax <;> simp [twoGroupsFormulas]

/-- **Geometry → CNF, two-groups family.**  A linear saturated design of size 17
and minimum frequency two, in which no unused pair of degree-two labels has two
common used neighbours in one group, but the unused degree-two pair `x, y` has a
common used neighbour `a` in group `k` and `b` in group `l`, yields a model of
one of the nine corrected formulas, given the profile split. -/
theorem twoGroups_geometry_model {D : Design 6} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x) (ov : SymNoTwo D)
    (x y : Label 6) (k l : Coord) (a b : Fin 6) (hxy : x.1 ≠ y.1) (unused : ¬ Used D x y)
    (fx : freq D x = 2) (fy : freq D y = 2) (kl : k ≠ l) (xk : x.1 ≠ k) (xl : x.1 ≠ l)
    (yk : y.1 ≠ k) (yl : y.1 ≠ l)
    (ha : Used D x (k, a) ∧ Used D y (k, a)) (hb : Used D x (l, b) ∧ Used D y (l, b))
    (prof : (∀ g, NoThreeLow D g) ∨ NoFourHigh D x.1 ∨ NoFourHigh D y.1 ∨
      NoFourHigh D k ∨ NoFourHigh D l) :
    ∃ F ∈ twoGroupsFormulas, ∃ v : ℕ → Bool, ∀ c ∈ F, NumberedHolds v c := by
  have unused' : ¬ Used D y x := fun h => unused (used_symm h)
  rcases prof with high | px | py | pk | pl
  · obtain ⟨δ, σ, lab, -, -, -, -, hE⟩ := two_shape_exists lin sat size min ov x y k l a b hxy
      unused fx fy kl xk xl yk yl ha hb
    exact ⟨_, highCNF_mem δ, high_model hE fun g => noThreeLow_rename (high (σ g))⟩
  · obtain ⟨δ, σ, lab, h0, -, -, -, hE⟩ := two_shape_exists lin sat size min ov x y k l a b hxy
      unused fx fy kl xk xl yk yl ha hb
    refine ⟨_, lowCNF_mem δ .zero, low_model hE .zero ?_⟩
    exact noFourHigh_rename (g := 0) (by rw [h0]; exact px)
  · obtain ⟨δ, σ, lab, h0, -, -, -, hE⟩ := two_shape_exists lin sat size min ov y x k l a b
      (Ne.symm hxy) unused' fy fx kl yk yl xk xl ⟨ha.2, ha.1⟩ ⟨hb.2, hb.1⟩
    refine ⟨_, lowCNF_mem δ .zero, low_model hE .zero ?_⟩
    exact noFourHigh_rename (g := 0) (by rw [h0]; exact py)
  · obtain ⟨δ, σ, lab, -, -, h2, -, hE⟩ := two_shape_exists lin sat size min ov x y k l a b hxy
      unused fx fy kl xk xl yk yl ha hb
    refine ⟨_, lowCNF_mem δ .two, low_model hE .two ?_⟩
    exact noFourHigh_rename (g := 2) (by rw [h2]; exact pk)
  · obtain ⟨δ, σ, lab, -, -, h2, -, hE⟩ := two_shape_exists lin sat size min ov x y l k b a hxy
      unused fx fy kl.symm xl xk yl yk hb ha
    refine ⟨_, lowCNF_mem δ .two, low_model hE .two ?_⟩
    exact noFourHigh_rename (g := 2) (by rw [h2]; exact pl)

#print axioms noThreeLow_of_card
#print axioms noFourHigh_of_card
#print axioms two_shape_exists
#print axioms two_sorted
#print axioms low_model
#print axioms high_model
#print axioms twoGroups_geometry_model

end LatinGap.PairEncoding.Families
