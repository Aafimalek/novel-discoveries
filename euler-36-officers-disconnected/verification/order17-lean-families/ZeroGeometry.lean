import FamilyCNF

/-!
# Zero-overlap family: geometry to the exact `zero` CNF

Branch 5 of the size-17, degree-two split in `order17-exact/README.md`: some
pair of degree-two labels in distinct groups is unused, and no unused pair of
degree-two labels has a common used neighbor (`NoOverlap`).

`zero_geometry_model` proves that every linear saturated design of size 17,
minimum frequency two, in this branch yields a Boolean valuation satisfying
all clauses of `zeroCNF`, the clause list of
`python min2_f17.py zero` (SHA-256 `13b12a92…86fc`).
-/

set_option maxHeartbeats 800000

namespace LatinGap.PairEncoding.Families
open LatinGap LatinGap.PairEncoding

def zeroCodes : List ℕ := [1222, 2233]

def zeroStarts : Coord → ℕ := archivePinnedPrefix zeroCodes

theorem zeroStarts_vals :
    zeroStarts 0 = 3 ∧ zeroStarts 1 = 3 ∧ zeroStarts 2 = 4 ∧ zeroStarts 3 = 4 := by decide

/-- The case block of `min2_f17.py zero`, in physical order. -/
def zeroPins : List (List ℤ) :=
  [[literal (degreeThresholdNumber 1 2 3) false],
   [literal (pairNumber ⟨0, 1, by decide, 0, 2⟩) false],
   [literal (wordNumber (decimalWord 1222)) true],
   [literal (wordNumber (decimalWord 2233)) true],
   [literal (pairNumber ⟨2, 3, by decide, 4, 4⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 4, 5⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 5, 4⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 5, 5⟩) true],
   [literal (degreeThresholdNumber 2 4 2) true],
   [literal (degreeThresholdNumber 2 5 2) true],
   [literal (degreeThresholdNumber 3 4 2) true],
   [literal (degreeThresholdNumber 3 5 2) true]]

def zeroCNF : List (List ℤ) := familyCNF zeroCodes zeroPins .zero zeroStarts

theorem forall_coord {P : Coord → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ g, P g := by
  intro g
  fin_cases g <;> assumption

theorem degreeOrderPairs_cases {codes : List ℕ} {g : Coord} {a b : Fin 6}
    (h : (a, b) ∈ archiveMinTwoDegreeOrderPairs codes g) :
    (archivePinnedPrefix codes g ≤ a.val ∧ a < b) ∨ (g = 1 ∧ a = 0 ∧ b = 1) := by
  unfold archiveMinTwoDegreeOrderPairs at h
  rcases List.mem_append.mp h with h | h
  · left
    obtain ⟨⟨r, hr⟩, _, e⟩ := List.mem_map.mp h
    have e1 := congrArg (fun p : Fin 6 × Fin 6 => p.1.val) e
    have e2 := congrArg (fun p : Fin 6 × Fin 6 => p.2.val) e
    change max (if g = 0 then 1 else 2) (archivePinnedPrefix codes g) + r = a.val at e1
    change max (if g = 0 then 1 else 2) (archivePinnedPrefix codes g) + r + 1 = b.val at e2
    have hm : archivePinnedPrefix codes g ≤
        max (if g = 0 then 1 else 2) (archivePinnedPrefix codes g) := le_max_right _ _
    refine ⟨by omega, ?_⟩
    change a.val < b.val
    omega
  · right
    split at h
    · rename_i hg
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      exact ⟨hg, h.1, h.2⟩
    · simp at h

/-- The normalized shape of a zero-overlap design before free-label sorting. -/
structure ZeroShape (E : Design 6) : Prop where
  lin : Linear E
  sat : Saturated E
  card : E.card = 17
  min : ∀ x : Label 6, 2 ≤ freq E x
  noOv : SymNoOverlap E
  x2 : freq E (0, 0) = 2
  y2 : freq E (1, 2) = 2
  xy : ¬ Used E (0, 0) (1, 2)
  w0 : decimalWord 0 ∈ E
  w1 : decimalWord 111 ∈ E
  w2 : decimalWord 1222 ∈ E
  w3 : decimalWord 2233 ∈ E
  anchor : freq E (1, 0) ≤ freq E (1, 1)
  rect : ∀ c d : Fin 6, 4 ≤ c.val → 4 ≤ d.val → Used E (2, c) (3, d)

theorem zero_shape_exists {D : Design 6} (lin : Linear D) (sat : Saturated D) (size : D.card = 17)
    (min : ∀ x : Label 6, 2 ≤ freq D x) (hno : SymNoOverlap D) (p : PairKey 6)
    (low : UnusedLow D p) : ∃ E : Design 6, ZeroShape E := by
  obtain ⟨i, j, hij, a, b⟩ := p
  obtain ⟨unused, fx, fy⟩ := low
  change ¬ Used D (i, a) (j, b) at unused
  change freq D (i, a) = 2 at fx
  change freq D (j, b) = 2 at fy
  have ij : i ≠ j := ne_of_lt hij
  have xw : ∃ u1 u2 : Word 6, u1 ≠ u2 ∧ u1 ∈ D ∧ u2 ∈ D ∧ u1 i = a ∧ u2 i = a ∧
      (∀ w ∈ D, w i = a → w = u1 ∨ w = u2) ∧ freq D (j, u1 j) ≤ freq D (j, u2 j) := by
    obtain ⟨u, v, ne, hu, hv, hui, hvi, hall⟩ := two_words fx
    rcases le_total (freq D (j, u j)) (freq D (j, v j)) with h | h
    · exact ⟨u, v, ne, hu, hv, hui, hvi, hall, h⟩
    · exact ⟨v, u, ne.symm, hv, hu, hvi, hui, fun w hw hwi => (hall w hw hwi).symm, h⟩
  obtain ⟨u1, u2, une, hu1, hu2, hu1i, hu2i, uall, uord⟩ := xw
  obtain ⟨y1, y2, yne, hy1, hy2, hy1j, hy2j, yall⟩ := two_words fy
  change y1 j = b at hy1j
  change y2 j = b at hy2j
  change ∀ w ∈ D, w j = b → w = y1 ∨ w = y2 at yall
  obtain ⟨σ, hσ0, hσ1⟩ := exists_coord_perm i j ij
  have n2i : i ≠ σ 2 := by rw [← hσ0]; exact σ.injective.ne (by decide)
  have n2j : j ≠ σ 2 := by rw [← hσ1]; exact σ.injective.ne (by decide)
  have n3i : i ≠ σ 3 := by rw [← hσ0]; exact σ.injective.ne (by decide)
  have n3j : j ≠ σ 3 := by rw [← hσ1]; exact σ.injective.ne (by decide)
  have hy1i : y1 i ≠ a := fun e => unused ⟨ij, y1, hy1, e, hy1j⟩
  have hy2i : y2 i ≠ a := fun e => unused ⟨ij, y2, hy2, e, hy2j⟩
  have hyi : y1 i ≠ y2 i := lin_sep lin hy1 hy2 yne ij.symm (hy1j.trans hy2j.symm)
  have hu1j : u1 j ≠ b := fun e => unused ⟨ij, u1, hu1, hu1i, e⟩
  have hu2j : u2 j ≠ b := fun e => unused ⟨ij, u2, hu2, hu2i, e⟩
  have huj : u1 j ≠ u2 j := lin_sep lin hu1 hu2 une ij (hu1i.trans hu2i.symm)
  have cross (g : Coord) (gi : i ≠ g) (gj : j ≠ g) (u y : Word 6) (hu : u ∈ D) (hui : u i = a)
      (hy : y ∈ D) (hyj : y j = b) : u g ≠ y g := fun e =>
    hno (i, a) (j, b) g (u g) ij unused fx fy ⟨gi, u, hu, hui, rfl⟩ ⟨gj, y, hy, hyj, e.symm⟩
  obtain ⟨L0, l0a, l0y1, l0y2⟩ := exists_perm_three a (y1 i) (y2 i) hy1i.symm hy2i.symm hyi
  obtain ⟨L1, l1u1, l1u2, l1b⟩ := exists_perm_three (u1 j) (u2 j) b huj hu1j hu2j
  obtain ⟨L2, l2u1, l2u2, l2y1, l2y2⟩ := exists_perm_four (u1 (σ 2)) (u2 (σ 2)) (y1 (σ 2))
    (y2 (σ 2)) (lin_sep lin hu1 hu2 une n2i (hu1i.trans hu2i.symm))
    (cross _ n2i n2j u1 y1 hu1 hu1i hy1 hy1j) (cross _ n2i n2j u1 y2 hu1 hu1i hy2 hy2j)
    (cross _ n2i n2j u2 y1 hu2 hu2i hy1 hy1j) (cross _ n2i n2j u2 y2 hu2 hu2i hy2 hy2j)
    (lin_sep lin hy1 hy2 yne n2j (hy1j.trans hy2j.symm))
  obtain ⟨L3, l3u1, l3u2, l3y1, l3y2⟩ := exists_perm_four (u1 (σ 3)) (u2 (σ 3)) (y1 (σ 3))
    (y2 (σ 3)) (lin_sep lin hu1 hu2 une n3i (hu1i.trans hu2i.symm))
    (cross _ n3i n3j u1 y1 hu1 hu1i hy1 hy1j) (cross _ n3i n3j u1 y2 hu1 hu1i hy2 hy2j)
    (cross _ n3i n3j u2 y1 hu2 hu2i hy1 hy1j) (cross _ n3i n3j u2 y2 hu2 hu2i hy2 hy2j)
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
    (by rw [lab2, l2u1]; decide) (by rw [lab3, l3u1]; decide))
  have w1 : decimalWord 111 ∈ E := img u2 hu2 111 (forall_coord
    (by rw [lab0, hσ0, hu2i, l0a]; decide) (by rw [lab1, hσ1, l1u2]; decide)
    (by rw [lab2, l2u2]; decide) (by rw [lab3, l3u2]; decide))
  have w2 : decimalWord 1222 ∈ E := img y1 hy1 1222 (forall_coord
    (by rw [lab0, hσ0, l0y1]; decide) (by rw [lab1, hσ1, hy1j, l1b]; decide)
    (by rw [lab2, l2y1]; decide) (by rw [lab3, l3y1]; decide))
  have w3 : decimalWord 2233 ∈ E := img y2 hy2 2233 (forall_coord
    (by rw [lab0, hσ0, l0y2]; decide) (by rw [lab1, hσ1, hy2j, l1b]; decide)
    (by rw [lab2, l2y2]; decide) (by rw [lab3, l3y2]; decide))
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
  have notX (g : Coord) (lg : lab g (u1 (σ g)) = 0) (lg' : lab g (u2 (σ g)) = 1)
      (c : Fin 6) (hc : 4 ≤ c.val) : ¬ Used E (0, 0) (g, c) := by
    intro hU
    obtain ⟨c', rfl⟩ := (lab g).surjective c
    have h := (rename_used σ lab D 0 g a c').1 (by rw [lab0, l0a]; exact hU)
    rw [hσ0] at h
    rcases used_of_two (x := (i, a)) uall h with rfl | rfl
    · rw [lg] at hc; exact absurd hc (by decide)
    · rw [lg'] at hc; exact absurd hc (by decide)
  have notY (g : Coord) (lg : lab g (y1 (σ g)) = 2) (lg' : lab g (y2 (σ g)) = 3)
      (c : Fin 6) (hc : 4 ≤ c.val) : ¬ Used E (1, 2) (g, c) := by
    intro hU
    obtain ⟨c', rfl⟩ := (lab g).surjective c
    have h := (rename_used σ lab D 1 g b c').1 (by rw [lab1, l1b]; exact hU)
    rw [hσ1] at h
    rcases used_of_two (x := (j, b)) yall h with rfl | rfl
    · rw [lg] at hc; exact absurd hc (by decide)
    · rw [lg'] at hc; exact absurd hc (by decide)
  have rect (c d : Fin 6) (hc : 4 ≤ c.val) (hd : 4 ≤ d.val) : Used E (2, c) (3, d) := by
    apply candidate_rectangle (renameDesign_saturated sat σ lab) (x := (0, 0)) (y := (1, 2)) (j := 2) (k := 3) (a := c) (b := d)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) xy
    · exact (mem_candidates (by decide) (by decide)).2
        ⟨notX 2 (by rw [lab2, l2u1]) (by rw [lab2, l2u2]) c hc,
         notY 2 (by rw [lab2, l2y1]) (by rw [lab2, l2y2]) c hc⟩
    · exact (mem_candidates (by decide) (by decide)).2
        ⟨notX 3 (by rw [lab3, l3u1]) (by rw [lab3, l3u2]) d hd,
         notY 3 (by rw [lab3, l3y1]) (by rw [lab3, l3y2]) d hd⟩
  exact ⟨E, renameDesign_linear lin σ lab, renameDesign_saturated sat σ lab,
    (renameDesign_card σ lab D).trans size, rename_min min σ lab, symNoOverlap_rename hno σ lab,
    x2, fy2E, xy, w0, w1, w2, w3, anchor, rect⟩

theorem zero_sorted {E : Design 6} (hE : ZeroShape E) :
    ∃ G : Design 6, ZeroShape G ∧
      (∀ (g : Coord) (a b : Fin 6), zeroStarts g ≤ a.val → a < b → freq G (g, a) ≤ freq G (g, b)) ∧
      ∀ (g : Coord) (a b : Fin 6), zeroStarts g ≤ a.val → a < b → freq G (g, a) = freq G (g, b) →
        firstDifferenceOrder (geometricIncidence G g) a b := by
  obtain ⟨p, fix, lin, sat, card, hfreq, hused, hwords, sorted, lexed⟩ :=
    sort_normalize hE.lin hE.sat zeroStarts
  obtain ⟨s0, s1, s2, s3⟩ := zeroStarts_vals
  have pf (g : Coord) (a : Fin 6) (h : a.val < zeroStarts g) : p g a = a := fix g a h
  have keep (w : Word 6) (hw : w ∈ E) (h : ∀ g, (w g).val < zeroStarts g) :=
    hwords w hw h
  refine ⟨_, ⟨lin, sat, card.trans hE.card, ?_, symNoOverlap_rename hE.noOv _ _, ?_, ?_, ?_,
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

theorem zeroPins_holds {G : Design 6} (hG : ZeroShape G) (v : ℕ → Bool)
    (core : ∀ x : Var 6, v (varNumber x) = (encode G).eval x)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) :
    ∀ c ∈ zeroPins, NumberedHolds v c := by
  have hP (p : PairKey 6) : v (pairNumber p) = (encode G).pair p := core (.pair p)
  have hW (w : Word 6) : v (wordNumber w) = (encode G).select w := core (.word w)
  have dpos (g : Coord) (a : Fin 6) (d : Fin 7) : 0 < degreeThresholdNumber g a d := by
    have := (degreeThresholdNumber_bounds g a d).1; omega
  have ppos (p : PairKey 6) : 0 < pairNumber p := by
    have := (pairNumber_bounds p).1; omega
  have rectU (c d : Fin 6) (hc : 4 ≤ c.val) (hd : 4 ≤ d.val) :
      NumberedHolds v [literal (pairNumber ⟨2, 3, by decide, c, d⟩) true] :=
    unit_holds (ppos _) ((hP _).trans ((pair_encode G _).2 (hG.rect c d hc hd)))
  have minU (g : Coord) (a : Fin 6) :
      NumberedHolds v [literal (degreeThresholdNumber g a 2) true] :=
    unit_holds (dpos _ _ _) ((deg g a 2).trans (decide_eq_true (hG.min (g, a))))
  intro c hc
  simp only [zeroPins, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact unit_holds (dpos _ _ _) ((deg 1 2 3).trans
      (decide_eq_false (show ¬ (3 ≤ freq G (1, 2)) by have := hG.y2; omega)))
  · exact unit_holds (ppos _) ((hP _).trans (pair_false hG.xy))
  · exact wordUnit_of_mem G v hW hG.w2
  · exact wordUnit_of_mem G v hW hG.w3
  · exact rectU 4 4 (by decide) (by decide)
  · exact rectU 4 5 (by decide) (by decide)
  · exact rectU 5 4 (by decide) (by decide)
  · exact rectU 5 5 (by decide) (by decide)
  · exact minU 2 4
  · exact minU 2 5
  · exact minU 3 4
  · exact minU 3 5

/-- **Geometry → CNF, zero-overlap family.** -/
theorem zero_geometry_model {D : Design 6} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (hno : NoOverlap D) (hlow : ∃ p : PairKey 6, UnusedLow D p) :
    ∃ v : ℕ → Bool, ∀ c ∈ zeroCNF, NumberedHolds v c := by
  obtain ⟨p, low⟩ := hlow
  obtain ⟨E, hE⟩ := zero_shape_exists lin sat size min (symNoOverlap_of hno) p low
  obtain ⟨G, hG, sorted, lexed⟩ := zero_sorted hE
  obtain ⟨v, core, deg, supp, count, excess⟩ := common_model hG.lin hG.sat hG.card hG.min
  refine ⟨v, familyCNF_holds hG.lin hG.sat hG.card hG.min zeroCodes zeroPins .zero zeroStarts v
    core deg supp count excess hG.w0 hG.w1 hG.x2 ?_ (zeroPins_holds hG v core deg)
    (noOverlap_of hG.noOv) ?_⟩
  · intro g a b hab
    rcases degreeOrderPairs_cases hab with ⟨h, lt⟩ | ⟨rfl, rfl, rfl⟩
    · exact sorted g a b h lt
    · exact hG.anchor
  · intro g a b hab
    obtain ⟨h, lt⟩ := familyLexPairs_range hab
    exact ⟨sorted g a b h lt, lexed g a b h lt⟩

#print axioms zero_shape_exists
#print axioms zero_sorted
#print axioms zero_geometry_model

end LatinGap.PairEncoding.Families
