import ZeroGeometry

/-!
# Two common neighbors in one group: geometry to the exact `q2` CNF

Branch 2 of the size-17, degree-two split in `order17-exact/README.md`: some
unused pair of degree-two labels has two distinct common used neighbors in one
other group.

`q2_geometry_model` proves that every linear saturated design of size 17,
minimum frequency two, in this branch yields a Boolean valuation satisfying
all clauses of `q2CNF`, the clause list of `python min2_f17.py q2`
(SHA-256 `4ebe184c…8275`).
-/

set_option maxHeartbeats 800000

namespace LatinGap.PairEncoding.Families
open LatinGap LatinGap.PairEncoding

def q2Codes : List ℕ := [1202, 2213]

def q2Starts : Coord → ℕ := archivePinnedPrefix q2Codes

/-- The archived generator sets the lexicographic start of group 3 to 6. -/
def q2LexStarts (g : Coord) : ℕ := if g = 3 then 6 else archivePinnedPrefix q2Codes g

theorem q2Starts_vals :
    q2Starts 0 = 3 ∧ q2Starts 1 = 3 ∧ q2Starts 2 = 2 ∧ q2Starts 3 = 4 := by decide

theorem q2Starts_le_lex : ∀ g : Coord, q2Starts g ≤ q2LexStarts g := by decide

/-- The case block of `min2_f17.py q2`, in physical order. -/
def q2Pins : List (List ℤ) :=
  [[literal (degreeThresholdNumber 1 2 3) false],
   [literal (pairNumber ⟨0, 1, by decide, 0, 2⟩) false],
   [literal (wordNumber (decimalWord 1202)) true],
   [literal (wordNumber (decimalWord 2213)) true],
   [literal (pairNumber ⟨2, 3, by decide, 2, 4⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 2, 5⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 3, 4⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 3, 5⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 4, 4⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 4, 5⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 5, 4⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 5, 5⟩) true],
   [literal (degreeThresholdNumber 2 2 2) true],
   [literal (degreeThresholdNumber 2 3 2) true],
   [literal (degreeThresholdNumber 2 4 2) true],
   [literal (degreeThresholdNumber 2 5 2) true],
   [literal (degreeThresholdNumber 3 4 4) true],
   [literal (degreeThresholdNumber 3 5 4) true],
   [literal (degreeThresholdNumber 3 4 3) false, literal (degreeThresholdNumber 3 5 3) true],
   [literal (degreeThresholdNumber 3 4 4) false, literal (degreeThresholdNumber 3 5 4) true],
   [literal (degreeThresholdNumber 3 4 5) false, literal (degreeThresholdNumber 3 5 5) true],
   [literal (degreeThresholdNumber 3 4 6) false, literal (degreeThresholdNumber 3 5 6) true]]

def q2CNF : List (List ℤ) := familyCNF q2Codes q2Pins .q2 q2LexStarts

structure Q2Shape (E : Design 6) : Prop where
  lin : Linear E
  sat : Saturated E
  card : E.card = 17
  min : ∀ x : Label 6, 2 ≤ freq E x
  x2 : freq E (0, 0) = 2
  y2 : freq E (1, 2) = 2
  xy : ¬ Used E (0, 0) (1, 2)
  w0 : decimalWord 0 ∈ E
  w1 : decimalWord 111 ∈ E
  w2 : decimalWord 1202 ∈ E
  w3 : decimalWord 2213 ∈ E
  anchor : freq E (1, 0) ≤ freq E (1, 1)
  rect : ∀ c d : Fin 6, 2 ≤ c.val → 4 ≤ d.val → Used E (2, c) (3, d)

theorem q2_shape_exists {D : Design 6} (lin : Linear D) (sat : Saturated D) (size : D.card = 17)
    (min : ∀ x : Label 6, 2 ≤ freq D x) (p : PairKey 6) (k : Coord) (c d : Fin 6)
    (low : UnusedLow D p) (cd : c ≠ d) (hc : Overlap D p k c) (hd : Overlap D p k d) :
    ∃ E : Design 6, Q2Shape E := by
  obtain ⟨i, j, hij, a, b⟩ := p
  have low' := low
  obtain ⟨unused, fx, fy⟩ := low'
  change ¬ Used D (i, a) (j, b) at unused
  change freq D (i, a) = 2 at fx
  change freq D (j, b) = 2 at fy
  change Used D (i, a) (k, c) ∧ Used D (j, b) (k, c) at hc
  change Used D (i, a) (k, d) ∧ Used D (j, b) (k, d) at hd
  have ij : i ≠ j := ne_of_lt hij
  have ik : i ≠ k := hc.1.1
  have jk : j ≠ k := hc.2.1
  -- Pair the two words through x and the two through y along their group-k labels.
  have words : ∃ u1 u2 y1 y2 : Word 6, u1 ≠ u2 ∧ u1 ∈ D ∧ u2 ∈ D ∧ u1 i = a ∧ u2 i = a ∧
      (∀ w ∈ D, w i = a → w = u1 ∨ w = u2) ∧ y1 ≠ y2 ∧ y1 ∈ D ∧ y2 ∈ D ∧ y1 j = b ∧ y2 j = b ∧
      (∀ w ∈ D, w j = b → w = y1 ∨ w = y2) ∧ u1 k = y1 k ∧ u2 k = y2 k ∧
      freq D (j, u1 j) ≤ freq D (j, u2 j) := by
    obtain ⟨u, v, une, hu, hv, hui, hvi, uall⟩ := two_words fx
    obtain ⟨y, z, yne, hy, hz, hyj, hzj, yall⟩ := two_words fy
    change u i = a at hui
    change v i = a at hvi
    change y j = b at hyj
    change z j = b at hzj
    change ∀ w ∈ D, w i = a → w = u ∨ w = v at uall
    change ∀ w ∈ D, w j = b → w = y ∨ w = z at yall
    -- the x-word and y-word carrying each common label
    have pick (e : Fin 6) (he : Used D (i, a) (k, e) ∧ Used D (j, b) (k, e)) :
        (e = u k ∨ e = v k) ∧ (e = y k ∨ e = z k) :=
      ⟨used_of_two (x := (i, a)) uall he.1, used_of_two (x := (j, b)) yall he.2⟩
    obtain ⟨xc, yc⟩ := pick c hc
    obtain ⟨xd, ydd⟩ := pick d hd
    -- Orient so that the first x-word carries c.
    have orient : ∃ uc ud : Word 6, uc ≠ ud ∧ uc ∈ D ∧ ud ∈ D ∧ uc i = a ∧ ud i = a ∧
        (∀ w ∈ D, w i = a → w = uc ∨ w = ud) ∧ uc k = c ∧ ud k = d := by
      rcases xc with ec | ec <;> rcases xd with ed | ed
      · exact absurd (ec.trans ed.symm) cd
      · exact ⟨u, v, une, hu, hv, hui, hvi, uall, ec.symm, ed.symm⟩
      · exact ⟨v, u, une.symm, hv, hu, hvi, hui, fun w hw h => (uall w hw h).symm,
          ec.symm, ed.symm⟩
      · exact absurd (ec.trans ed.symm) cd
    have orientY : ∃ yc yd : Word 6, yc ≠ yd ∧ yc ∈ D ∧ yd ∈ D ∧ yc j = b ∧ yd j = b ∧
        (∀ w ∈ D, w j = b → w = yc ∨ w = yd) ∧ yc k = c ∧ yd k = d := by
      rcases yc with ec | ec <;> rcases ydd with ed | ed
      · exact absurd (ec.trans ed.symm) cd
      · exact ⟨y, z, yne, hy, hz, hyj, hzj, yall, ec.symm, ed.symm⟩
      · exact ⟨z, y, yne.symm, hz, hy, hzj, hyj, fun w hw h => (yall w hw h).symm,
          ec.symm, ed.symm⟩
      · exact absurd (ec.trans ed.symm) cd
    obtain ⟨uc, ud, ucne, huc, hud, huci, hudi, ucall, hcuc, hdud⟩ := orient
    obtain ⟨yc', yd', ycne, hyc, hyd, hycj, hydj, ycall, hcyc, hdyd⟩ := orientY
    rcases le_total (freq D (j, uc j)) (freq D (j, ud j)) with h | h
    · exact ⟨uc, ud, yc', yd', ucne, huc, hud, huci, hudi, ucall, ycne, hyc, hyd, hycj, hydj,
        ycall, hcuc.trans hcyc.symm, hdud.trans hdyd.symm, h⟩
    · exact ⟨ud, uc, yd', yc', ucne.symm, hud, huc, hudi, huci,
        fun w hw h => (ucall w hw h).symm, ycne.symm, hyd, hyc, hydj, hycj,
        fun w hw h => (ycall w hw h).symm, hdud.trans hdyd.symm, hcuc.trans hcyc.symm, h⟩
  obtain ⟨u1, u2, y1, y2, une, hu1, hu2, hu1i, hu2i, uall, yne, hy1, hy2, hy1j, hy2j, yall,
    k1, k2, uord⟩ := words
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_coord_perm3 i j k ij ik jk
  have n3i : i ≠ σ 3 := by rw [← hσ0]; exact σ.injective.ne (by decide)
  have n3j : j ≠ σ 3 := by rw [← hσ1]; exact σ.injective.ne (by decide)
  have n3k : k ≠ σ 3 := by rw [← hσ2]; exact σ.injective.ne (by decide)
  have hy1i : y1 i ≠ a := fun e => unused ⟨ij, y1, hy1, e, hy1j⟩
  have hy2i : y2 i ≠ a := fun e => unused ⟨ij, y2, hy2, e, hy2j⟩
  have hyi : y1 i ≠ y2 i := lin_sep lin hy1 hy2 yne ij.symm (hy1j.trans hy2j.symm)
  have hu1j : u1 j ≠ b := fun e => unused ⟨ij, u1, hu1, hu1i, e⟩
  have hu2j : u2 j ≠ b := fun e => unused ⟨ij, u2, hu2, hu2i, e⟩
  have huj : u1 j ≠ u2 j := lin_sep lin hu1 hu2 une ij (hu1i.trans hu2i.symm)
  have huk : u1 k ≠ u2 k := lin_sep lin hu1 hu2 une ik (hu1i.trans hu2i.symm)
  have ov1 : Overlap D ⟨i, j, hij, a, b⟩ k (u1 k) :=
    ⟨⟨ik, u1, hu1, hu1i, rfl⟩, ⟨jk, y1, hy1, hy1j, k1.symm⟩⟩
  have ov2 : Overlap D ⟨i, j, hij, a, b⟩ k (u2 k) :=
    ⟨⟨ik, u2, hu2, hu2i, rfl⟩, ⟨jk, y2, hy2, hy2j, k2.symm⟩⟩
  have cross (u y : Word 6) (hu : u ∈ D) (hui : u i = a) (hy : y ∈ D) (hyj : y j = b) :
      u (σ 3) ≠ y (σ 3) := fun e =>
    two_overlaps_forbid_opposite lin sat size min low ik jk n3i n3j n3k huk ov1 ov2
      ⟨⟨n3i, u, hu, hui, rfl⟩, ⟨n3j, y, hy, hyj, e.symm⟩⟩
  obtain ⟨L0, l0a, l0y1, l0y2⟩ := exists_perm_three a (y1 i) (y2 i) hy1i.symm hy2i.symm hyi
  obtain ⟨L1, l1u1, l1u2, l1b⟩ := exists_perm_three (u1 j) (u2 j) b huj hu1j hu2j
  obtain ⟨L2, l2u1, l2u2⟩ := exists_perm_two (u1 k) (u2 k) huk
  obtain ⟨L3, l3u1, l3u2, l3y1, l3y2⟩ := exists_perm_four (u1 (σ 3)) (u2 (σ 3)) (y1 (σ 3))
    (y2 (σ 3)) (lin_sep lin hu1 hu2 une n3i (hu1i.trans hu2i.symm))
    (cross u1 y1 hu1 hu1i hy1 hy1j) (cross u1 y2 hu1 hu1i hy2 hy2j)
    (cross u2 y1 hu2 hu2i hy1 hy1j) (cross u2 y2 hu2 hu2i hy2 hy2j)
    (lin_sep lin hy1 hy2 yne n3j (hy1j.trans hy2j.symm))
  let lab : Coord → Fin 6 ≃ Fin 6 := ![L0, L1, L2, L3]
  have lab0 : lab 0 = L0 := rfl
  have lab1 : lab 1 = L1 := rfl
  have lab2 : lab 2 = L2 := rfl
  have lab3 : lab 3 = L3 := rfl
  let E := renameDesign σ lab D
  have img (w : Word 6) (hw : w ∈ D) (n : ℕ) (h : ∀ g, lab g (w (σ g)) = decimalWord n g) :
      decimalWord n ∈ E := by
    have e : renameWords σ lab w = decimalWord n := funext fun g => h g
    rw [← e]
    exact rename_mem hw
  have w0 : decimalWord 0 ∈ E := img u1 hu1 0 (forall_coord
    (by rw [lab0, hσ0, hu1i, l0a]; decide) (by rw [lab1, hσ1, l1u1]; decide)
    (by rw [lab2, hσ2, l2u1]; decide) (by rw [lab3, l3u1]; decide))
  have w1 : decimalWord 111 ∈ E := img u2 hu2 111 (forall_coord
    (by rw [lab0, hσ0, hu2i, l0a]; decide) (by rw [lab1, hσ1, l1u2]; decide)
    (by rw [lab2, hσ2, l2u2]; decide) (by rw [lab3, l3u2]; decide))
  have w2 : decimalWord 1202 ∈ E := img y1 hy1 1202 (forall_coord
    (by rw [lab0, hσ0, l0y1]; decide) (by rw [lab1, hσ1, hy1j, l1b]; decide)
    (by rw [lab2, hσ2, ← k1, l2u1]; decide) (by rw [lab3, l3y1]; decide))
  have w3 : decimalWord 2213 ∈ E := img y2 hy2 2213 (forall_coord
    (by rw [lab0, hσ0, l0y2]; decide) (by rw [lab1, hσ1, hy2j, l1b]; decide)
    (by rw [lab2, hσ2, ← k2, l2u2]; decide) (by rw [lab3, l3y2]; decide))
  have x2 : freq E (0, 0) = 2 := by
    have h := rename_freq σ lab D 0 a
    rw [lab0, l0a, hσ0, fx] at h
    exact h
  have fy2E : freq E (1, 2) = 2 := by
    have h := rename_freq σ lab D 1 b
    rw [lab1, l1b, hσ1, fy] at h
    exact h
  have xy : ¬ Used E (0, 0) (1, 2) := by
    intro hU
    have h := (rename_used σ lab D 0 1 a b).1 (by rw [lab0, lab1, l0a, l1b]; exact hU)
    rw [hσ0, hσ1] at h
    exact unused h
  have anchor : freq E (1, 0) ≤ freq E (1, 1) := by
    have h1 := rename_freq σ lab D 1 (u1 j)
    have h2 := rename_freq σ lab D 1 (u2 j)
    rw [lab1, l1u1, hσ1] at h1
    rw [lab1, l1u2, hσ1] at h2
    change freq E (1, 0) = _ at h1
    change freq E (1, 1) = _ at h2
    rw [h1, h2]
    exact uord
  have notX (g : Coord) (m : ℕ) (h1 : (lab g (u1 (σ g))).val < m)
      (h2 : (lab g (u2 (σ g))).val < m) (e : Fin 6) (he : m ≤ e.val) :
      ¬ Used E (0, 0) (g, e) := by
    intro hU
    obtain ⟨e', rfl⟩ := (lab g).surjective e
    have h := (rename_used σ lab D 0 g a e').1 (by rw [lab0, l0a]; exact hU)
    rw [hσ0] at h
    rcases used_of_two (x := (i, a)) uall h with rfl | rfl <;> omega
  have notY (g : Coord) (m : ℕ) (h1 : (lab g (y1 (σ g))).val < m)
      (h2 : (lab g (y2 (σ g))).val < m) (e : Fin 6) (he : m ≤ e.val) :
      ¬ Used E (1, 2) (g, e) := by
    intro hU
    obtain ⟨e', rfl⟩ := (lab g).surjective e
    have h := (rename_used σ lab D 1 g b e').1 (by rw [lab1, l1b]; exact hU)
    rw [hσ1] at h
    rcases used_of_two (x := (j, b)) yall h with rfl | rfl <;> omega
  have rect (e f : Fin 6) (he : 2 ≤ e.val) (hf : 4 ≤ f.val) : Used E (2, e) (3, f) := by
    apply candidate_rectangle (renameDesign_saturated sat σ lab) (x := (0, 0)) (y := (1, 2))
      (j := 2) (k := 3) (a := e) (b := f)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) xy
    · exact (mem_candidates (by decide) (by decide)).2
        ⟨notX 2 2 (by rw [lab2, hσ2, l2u1]; decide) (by rw [lab2, hσ2, l2u2]; decide) e he,
         notY 2 2 (by rw [lab2, hσ2, ← k1, l2u1]; decide)
          (by rw [lab2, hσ2, ← k2, l2u2]; decide) e he⟩
    · exact (mem_candidates (by decide) (by decide)).2
        ⟨notX 3 4 (by rw [lab3, l3u1]; decide) (by rw [lab3, l3u2]; decide) f hf,
         notY 3 4 (by rw [lab3, l3y1]; decide) (by rw [lab3, l3y2]; decide) f hf⟩
  exact ⟨E, renameDesign_linear lin σ lab, renameDesign_saturated sat σ lab,
    (renameDesign_card σ lab D).trans size, rename_min min σ lab,
    x2, fy2E, xy, w0, w1, w2, w3, anchor, rect⟩

theorem q2_sorted {E : Design 6} (hE : Q2Shape E) :
    ∃ G : Design 6, Q2Shape G ∧
      (∀ (g : Coord) (a b : Fin 6), q2Starts g ≤ a.val → a < b → freq G (g, a) ≤ freq G (g, b)) ∧
      ∀ (g : Coord) (a b : Fin 6), q2Starts g ≤ a.val → a < b → freq G (g, a) = freq G (g, b) →
        firstDifferenceOrder (geometricIncidence G g) a b := by
  obtain ⟨p, fix, lin, sat, card, hfreq, hused, hwords, sorted, lexed⟩ :=
    sort_normalize hE.lin hE.sat q2Starts
  obtain ⟨s0, s1, s2, s3⟩ := q2Starts_vals
  have pf (g : Coord) (a : Fin 6) (h : a.val < q2Starts g) : p g a = a := fix g a h
  have keep (w : Word 6) (hw : w ∈ E) (h : ∀ g, (w g).val < q2Starts g) :=
    hwords w hw h
  refine ⟨_, ⟨lin, sat, card.trans hE.card, ?_, ?_, ?_, ?_,
    keep _ hE.w0 (by decide), keep _ hE.w1 (by decide), keep _ hE.w2 (by decide),
    keep _ hE.w3 (by decide), ?_, ?_⟩, sorted, lexed⟩
  · rintro ⟨g, a⟩
    rw [hfreq]
    exact hE.min _
  · rw [hfreq, pf 0 0 (by rw [s0]; decide)]
    exact hE.x2
  · rw [hfreq, pf 1 2 (by rw [s1]; decide)]
    exact hE.y2
  · rw [hused, pf 0 0 (by rw [s0]; decide), pf 1 2 (by rw [s1]; decide)]
    exact hE.xy
  · rw [hfreq, hfreq, pf 1 0 (by rw [s1]; decide), pf 1 1 (by rw [s1]; decide)]
    exact hE.anchor
  · intro c d hc hd
    rw [hused]
    have hc' := fixes_ge fix 2 c (by rw [s2]; exact hc)
    have hd' := fixes_ge fix 3 d (by rw [s3]; exact hd)
    rw [s2] at hc'
    rw [s3] at hd'
    exact hE.rect _ _ hc' hd'

theorem q2_four_le_freq {G : Design 6} (hG : Q2Shape G) (d : Fin 6) (hd : 4 ≤ d.val) :
    4 ≤ freq G (3, d) := by
  have hne : (3, d).1 ≠ (2 : Coord) := (by decide : (3 : Coord) ≠ 2)
  rw [← card_neighbors hG.lin hne]
  have sub : ({2, 3, 4, 5} : Finset (Fin 6)) ⊆ neighbors G (3, d) 2 := by
    intro e he
    rw [mem_neighbors hne]
    apply used_symm
    apply hG.rect e d _ hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  exact le_trans (by decide) (Finset.card_le_card sub)

theorem q2Pins_holds {G : Design 6} (hG : Q2Shape G) (v : ℕ → Bool)
    (core : ∀ x : Var 6, v (varNumber x) = (encode G).eval x)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a)))
    (order45 : freq G (3, 4) ≤ freq G (3, 5)) :
    ∀ c ∈ q2Pins, NumberedHolds v c := by
  have hP (p : PairKey 6) : v (pairNumber p) = (encode G).pair p := core (.pair p)
  have hW (w : Word 6) : v (wordNumber w) = (encode G).select w := core (.word w)
  have dpos (g : Coord) (a : Fin 6) (d : Fin 7) : 0 < degreeThresholdNumber g a d := by
    have := (degreeThresholdNumber_bounds g a d).1; omega
  have ppos (p : PairKey 6) : 0 < pairNumber p := by
    have := (pairNumber_bounds p).1; omega
  have rectU (c d : Fin 6) (hc : 2 ≤ c.val) (hd : 4 ≤ d.val) :
      NumberedHolds v [literal (pairNumber ⟨2, 3, by decide, c, d⟩) true] :=
    unit_holds (ppos _) ((hP _).trans ((pair_encode G _).2 (hG.rect c d hc hd)))
  have minU (g : Coord) (a : Fin 6) :
      NumberedHolds v [literal (degreeThresholdNumber g a 2) true] :=
    unit_holds (dpos _ _ _) ((deg g a 2).trans (decide_eq_true (hG.min (g, a))))
  have highU (d : Fin 6) (hd : 4 ≤ d.val) :
      NumberedHolds v [literal (degreeThresholdNumber 3 d 4) true] :=
    unit_holds (dpos _ _ _) ((deg 3 d 4).trans (decide_eq_true (q2_four_le_freq hG d hd)))
  have orderC (t : Fin 7) : NumberedHolds v
      [literal (degreeThresholdNumber 3 4 t) false, literal (degreeThresholdNumber 3 5 t) true] := by
    by_cases le : t.val ≤ freq G (3, 4)
    · exact holds_literal_of_mem (id := degreeThresholdNumber 3 5 t) (b := true) (by simp)
        (dpos _ _ _) ((deg 3 5 t).trans (decide_eq_true (le.trans order45)))
    · exact holds_literal_of_mem (id := degreeThresholdNumber 3 4 t) (b := false) (by simp)
        (dpos _ _ _) ((deg 3 4 t).trans (decide_eq_false le))
  intro c hc
  simp only [q2Pins, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact unit_holds (dpos _ _ _) ((deg 1 2 3).trans
      (decide_eq_false (show ¬ (3 ≤ freq G (1, 2)) by have := hG.y2; omega)))
  · exact unit_holds (ppos _) ((hP _).trans (pair_false hG.xy))
  · exact wordUnit_of_mem G v hW hG.w2
  · exact wordUnit_of_mem G v hW hG.w3
  · exact rectU 2 4 (by decide) (by decide)
  · exact rectU 2 5 (by decide) (by decide)
  · exact rectU 3 4 (by decide) (by decide)
  · exact rectU 3 5 (by decide) (by decide)
  · exact rectU 4 4 (by decide) (by decide)
  · exact rectU 4 5 (by decide) (by decide)
  · exact rectU 5 4 (by decide) (by decide)
  · exact rectU 5 5 (by decide) (by decide)
  · exact minU 2 2
  · exact minU 2 3
  · exact minU 2 4
  · exact minU 2 5
  · exact highU 4 (by decide)
  · exact highU 5 (by decide)
  · exact orderC 3
  · exact orderC 4
  · exact orderC 5
  · exact orderC 6

/-- **Geometry → CNF, two common neighbors in one group.** -/
theorem q2_geometry_model {D : Design 6} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (hq2 : ∃ (p : PairKey 6) (k : Coord) (a b : Fin 6),
      UnusedLow D p ∧ a ≠ b ∧ Overlap D p k a ∧ Overlap D p k b) :
    ∃ v : ℕ → Bool, ∀ c ∈ q2CNF, NumberedHolds v c := by
  obtain ⟨p, k, c, d, low, cd, hc, hd⟩ := hq2
  obtain ⟨E, hE⟩ := q2_shape_exists lin sat size min p k c d low cd hc hd
  obtain ⟨G, hG, sorted, lexed⟩ := q2_sorted hE
  obtain ⟨s0, s1, s2, s3⟩ := q2Starts_vals
  obtain ⟨v, core, deg, supp, count, excess⟩ := common_model hG.lin hG.sat hG.card hG.min
  refine ⟨v, familyCNF_holds hG.lin hG.sat hG.card hG.min q2Codes q2Pins .q2 q2LexStarts v
    core deg supp count excess hG.w0 hG.w1 hG.x2 ?_
    (q2Pins_holds hG v core deg (sorted 3 4 5 (by rw [s3]; decide) (by decide))) trivial ?_⟩
  · intro g a b hab
    rcases degreeOrderPairs_cases hab with ⟨h, lt⟩ | ⟨rfl, rfl, rfl⟩
    · exact sorted g a b h lt
    · exact hG.anchor
  · intro g a b hab
    obtain ⟨h, lt⟩ := familyLexPairs_range hab
    have h' := (q2Starts_le_lex g).trans h
    exact ⟨sorted g a b h' lt, lexed g a b h' lt⟩

#print axioms q2_shape_exists
#print axioms q2_sorted
#print axioms q2_geometry_model

end LatinGap.PairEncoding.Families
