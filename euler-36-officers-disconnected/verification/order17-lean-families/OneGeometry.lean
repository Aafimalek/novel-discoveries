import ZeroGeometry

/-!
# Single-overlap family: geometry to the `one` CNF without the anchor order

Branch 4 of the size-17, degree-two split in `order17-exact/README.md`: some
unused pair of degree-two labels has a common used neighbor, and no unused
pair of degree-two labels has two common used neighbors in total
(`NoTwoOnOneSide ∧ NoTwoSides`).

The archived generator (`min2_f17.py one`) also adds the four degree-order rows
`freq(1,0) ≤ freq(1,1)` of the anchored base.  In this branch the two words
through `x` are *not* interchangeable (the first one carries the shared
neighbor), so those four rows are not justified by the written normalization.
`oneCNF` is the archived clause list with exactly those rows removed, which is
the formula produced by `exp/drop_anchor_order.py`.

`one_geometry_model` proves that every linear saturated design of size 17,
minimum frequency two, in this branch yields a Boolean valuation satisfying all
clauses of `oneCNF`.
-/

set_option maxHeartbeats 800000

namespace LatinGap.PairEncoding.Families
open LatinGap LatinGap.PairEncoding

/-! ## At most one common neighbor, in label-symmetric form -/

def SymOneOverlap (D : Design 6) : Prop :=
  ∀ (x y : Label 6) (k l : Coord) (c d : Fin 6), x.1 ≠ y.1 → ¬ Used D x y →
    freq D x = 2 → freq D y = 2 → Used D x (k, c) → Used D y (k, c) →
    Used D x (l, d) → Used D y (l, d) → k = l ∧ c = d

theorem symOneOverlap_of {D : Design 6} (h1 : NoTwoOnOneSide D) (h2 : NoTwoSides D) :
    SymOneOverlap D := by
  have key (p : PairKey 6) (k l : Coord) (c d : Fin 6) (low : UnusedLow D p)
      (o1 : Overlap D p k c) (o2 : Overlap D p l d) : k = l ∧ c = d := by
    by_cases kl : k = l
    · subst kl
      refine ⟨rfl, ?_⟩
      by_contra cd
      exact h1 p k c d low cd o1 o2
    · exact absurd o2 (h2 p k l c d low kl o1)
  rintro ⟨i, a⟩ ⟨j, b⟩ k l c d ne hu hx hy u1 v1 u2 v2
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact key ⟨i, j, lt, a, b⟩ k l c d ⟨hu, hx, hy⟩ ⟨u1, v1⟩ ⟨u2, v2⟩
  · exact key ⟨j, i, gt, b, a⟩ k l c d ⟨fun e => hu (used_symm e), hy, hx⟩ ⟨v1, u1⟩ ⟨v2, u2⟩

theorem oneInvariant_of {D : Design 6} (h : SymOneOverlap D) :
    NoTwoOnOneSide D ∧ NoTwoSides D := by
  constructor
  · intro p k c d low cd o1 o2
    exact cd (h (p.i, p.a) (p.j, p.b) k k c d (ne_of_lt p.increasing) low.1 low.2.1 low.2.2
      o1.1 o1.2 o2.1 o2.2).2
  · intro p k l c d low kl o1 o2
    exact kl (h (p.i, p.a) (p.j, p.b) k l c d (ne_of_lt p.increasing) low.1 low.2.1 low.2.2
      o1.1 o1.2 o2.1 o2.2).1

theorem symOneOverlap_rename {D : Design 6} (h : SymOneOverlap D)
    (idx : Coord ≃ Coord) (lab : Coord → Fin 6 ≃ Fin 6) :
    SymOneOverlap (renameDesign idx lab D) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ k l c d ne hu hx hy u1 v1 u2 v2
  obtain ⟨a', rfl⟩ := (lab i).surjective a
  obtain ⟨b', rfl⟩ := (lab j).surjective b
  obtain ⟨c', rfl⟩ := (lab k).surjective c
  obtain ⟨d', rfl⟩ := (lab l).surjective d
  rw [rename_used] at hu u1 v1 u2 v2
  rw [rename_freq] at hx hy
  obtain ⟨e1, e2⟩ := h (idx i, a') (idx j, b') (idx k) (idx l) c' d'
    (fun e => ne (idx.injective e)) hu hx hy u1 v1 u2 v2
  have kl : k = l := idx.injective e1
  subst kl
  exact ⟨rfl, by rw [e2]⟩

/-! ## The clause list -/

def oneCodes : List ℕ := [1202, 2223]

def oneStarts : Coord → ℕ := archivePinnedPrefix oneCodes

theorem oneStarts_vals :
    oneStarts 0 = 3 ∧ oneStarts 1 = 3 ∧ oneStarts 2 = 3 ∧ oneStarts 3 = 4 := by decide

/-- The case block of `min2_f17.py one`, in physical order. -/
def onePins : List (List ℤ) :=
  [[literal (degreeThresholdNumber 1 2 3) false],
   [literal (pairNumber ⟨0, 1, by decide, 0, 2⟩) false],
   [literal (wordNumber (decimalWord 1202)) true],
   [literal (wordNumber (decimalWord 2223)) true],
   [literal (pairNumber ⟨2, 3, by decide, 3, 4⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 3, 5⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 4, 4⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 4, 5⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 5, 4⟩) true],
   [literal (pairNumber ⟨2, 3, by decide, 5, 5⟩) true],
   [literal (degreeThresholdNumber 2 3 2) true],
   [literal (degreeThresholdNumber 2 4 2) true],
   [literal (degreeThresholdNumber 2 5 2) true],
   [literal (degreeThresholdNumber 3 4 3) true],
   [literal (degreeThresholdNumber 3 5 3) true]]

/-- The four anchored-base rows `freq(1,0) ≤ freq(1,1)` that are dropped. -/
def anchorOrderRows : List (List ℤ) :=
  (thresholdIndices 3).map fun d =>
    [literal (degreeThresholdNumber 1 0 d) false, literal (degreeThresholdNumber 1 1 d) true]

def oneCNF : List (List ℤ) :=
  (familyCNF oneCodes onePins .one oneStarts).filter fun c => !(anchorOrderRows.contains c)

theorem mem_oneCNF {c : List ℤ} (h : c ∈ familyCNF oneCodes onePins .one oneStarts)
    (fresh : anchorOrderRows.contains c = false) : c ∈ oneCNF :=
  List.mem_filter.mpr ⟨h, by simp only [fresh, Bool.not_false]⟩

/-- `familyCNF_holds` with the group-1 anchor order omitted. -/
theorem familyCNF_holds_skipAnchor {G : Design 6} (lin : Linear G) (sat : Saturated G)
    (size : G.card = 17)
    (min : ∀ x : Label 6, 2 ≤ freq G x) (codes : List ℕ) (pins : List (List ℤ))
    (case : OverlapCase) (starts : Coord → ℕ) (v : ℕ → Bool)
    (core : ∀ x : Var 6, v (varNumber x) = (encode G).eval x)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a)))
    (supp : ∀ c ∈ archivedSupportPrefix, NumberedHolds v c)
    (count : ∀ c ∈ archiveProjectionCountBlock, NumberedHolds v c)
    (excess : ∀ g : Coord, ∀ c ∈ archiveDegreeExcessCountBlock g, NumberedHolds v c)
    (anchor0 : decimalWord 0 ∈ G) (anchor1 : decimalWord 111 ∈ G)
    (x2 : freq G (0, 0) = 2)
    (order : ∀ (g : Coord) (a b : Fin 6), (a, b) ∈ archiveMinTwoDegreeOrderPairs codes g →
      ¬ (g = 1 ∧ a = 0 ∧ b = 1) → freq G (g, a) ≤ freq G (g, b))
    (pinsOK : ∀ c ∈ pins, NumberedHolds v c)
    (inv : OverlapInvariant G case)
    (lexOK : ∀ (g : Coord) (a b : Fin 6), (a, b) ∈ familyLexPairs starts g →
      freq G (g, a) ≤ freq G (g, b) ∧
        (freq G (g, a) = freq G (g, b) → firstDifferenceOrder (geometricIncidence G g) a b)) :
    ∀ c ∈ familyCNF codes pins case starts, c ∉ anchorOrderRows → NumberedHolds v c := by
  have hP (p : PairKey 6) : v (pairNumber p) = (encode G).pair p := core (.pair p)
  have hW (w : Word 6) : v (wordNumber w) = (encode G).select w := core (.word w)
  intro c hc fresh
  simp only [familyCNF, List.mem_append] at hc
  rcases hc with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact supp c h
  · exact count c h
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl
    · exact wordUnit_of_mem G v hW anchor0
    · exact wordUnit_of_mem G v hW anchor1
  · obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hg
    apply degreeBlock_holds v 2 g a (freq G (g, a)) ?_ (deg g a) ?_ c ha
    · have e : (fun b => v (pairNumber (degreeNeighborPair g a b))) =
          fun b => (encode G).pair (degreeNeighborPair g a b) :=
        funext fun b => hP (degreeNeighborPair g a b)
      rw [e, patternCount_eq_freq lin]
    · refine ⟨min (g, a), ?_⟩
      rintro ⟨rfl, rfl⟩
      exact x2
  · obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨a, b⟩, hab, hd⟩ := List.mem_flatMap.mp hg
    obtain ⟨d, hdmem, rfl⟩ := List.mem_map.mp hd
    by_cases skip : g = 1 ∧ a = 0 ∧ b = 1
    · obtain ⟨rfl, rfl, rfl⟩ := skip
      exact (fresh (List.mem_map_of_mem hdmem)).elim
    have mono := order g a b hab skip
    by_cases le : d.val ≤ freq G (g, a)
    · exact holds_literal_of_mem (id := degreeThresholdNumber g b d) (b := true) (by simp)
        (by have := (degreeThresholdNumber_bounds g b d).1; omega)
        ((deg g b d).trans (decide_eq_true (le.trans mono)))
    · exact holds_literal_of_mem (id := degreeThresholdNumber g a d) (b := false) (by simp)
        (by have := (degreeThresholdNumber_bounds g a d).1; omega)
        ((deg g a d).trans (decide_eq_false le))
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact archivedCandidateNumbered_holds G sat v hP (wordAtOrdinal i)
  · obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp h
    exact excess g c hg
  · exact pinsOK c h
  · exact geometry_satisfies_archiveMinTwoCandidateRectangleBlock lin sat v hP deg c h
  · exact geometry_satisfies_archived_overlap_block lin sat size min case inv v hP deg c h
  · obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨a, b⟩, hab, habc⟩ := List.mem_flatMap.mp hg
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp habc
    obtain ⟨bits, _, hbits⟩ := List.mem_flatMap.mp hk
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hbits
    obtain ⟨mono, tie⟩ := lexOK g a b hab
    exact lexClause_holds lin v core deg g a b k bits d mono tie

/-! ## Normalization -/

/-- The normalized shape of a single-overlap design before free-label sorting. -/
structure OneShape (E : Design 6) : Prop where
  lin : Linear E
  sat : Saturated E
  card : E.card = 17
  min : ∀ x : Label 6, 2 ≤ freq E x
  ov : SymOneOverlap E
  x2 : freq E (0, 0) = 2
  y2 : freq E (1, 2) = 2
  xy : ¬ Used E (0, 0) (1, 2)
  w0 : decimalWord 0 ∈ E
  w1 : decimalWord 111 ∈ E
  w2 : decimalWord 1202 ∈ E
  w3 : decimalWord 2223 ∈ E
  rect : ∀ c d : Fin 6, 3 ≤ c.val → 4 ≤ d.val → Used E (2, c) (3, d)

theorem one_shape_exists {D : Design 6} (lin : Linear D) (sat : Saturated D) (size : D.card = 17)
    (min : ∀ x : Label 6, 2 ≤ freq D x) (hov : SymOneOverlap D) (p : PairKey 6) (k : Coord)
    (c : Fin 6) (low : UnusedLow D p) (hc : Overlap D p k c) :
    ∃ E : Design 6, OneShape E := by
  obtain ⟨i, j, hij, a, b⟩ := p
  obtain ⟨unused, fx, fy⟩ := low
  change ¬ Used D (i, a) (j, b) at unused
  change freq D (i, a) = 2 at fx
  change freq D (j, b) = 2 at fy
  change Used D (i, a) (k, c) ∧ Used D (j, b) (k, c) at hc
  have ij : i ≠ j := ne_of_lt hij
  have ik : i ≠ k := hc.1.1
  have jk : j ≠ k := hc.2.1
  -- the x-word and the y-word carrying the shared neighbor come first
  have xw : ∃ u1 u2 : Word 6, u1 ≠ u2 ∧ u1 ∈ D ∧ u2 ∈ D ∧ u1 i = a ∧ u2 i = a ∧
      (∀ w ∈ D, w i = a → w = u1 ∨ w = u2) ∧ u1 k = c := by
    obtain ⟨u, v, ne, hu, hv, hui, hvi, hall⟩ := two_words fx
    change u i = a at hui
    change v i = a at hvi
    change ∀ w ∈ D, w i = a → w = u ∨ w = v at hall
    rcases used_of_two (x := (i, a)) hall hc.1 with e | e
    · exact ⟨u, v, ne, hu, hv, hui, hvi, hall, e.symm⟩
    · exact ⟨v, u, ne.symm, hv, hu, hvi, hui, fun w hw hwi => (hall w hw hwi).symm, e.symm⟩
  have yw : ∃ y1 y2 : Word 6, y1 ≠ y2 ∧ y1 ∈ D ∧ y2 ∈ D ∧ y1 j = b ∧ y2 j = b ∧
      (∀ w ∈ D, w j = b → w = y1 ∨ w = y2) ∧ y1 k = c := by
    obtain ⟨u, v, ne, hu, hv, hui, hvi, hall⟩ := two_words fy
    change u j = b at hui
    change v j = b at hvi
    change ∀ w ∈ D, w j = b → w = u ∨ w = v at hall
    rcases used_of_two (x := (j, b)) hall hc.2 with e | e
    · exact ⟨u, v, ne, hu, hv, hui, hvi, hall, e.symm⟩
    · exact ⟨v, u, ne.symm, hv, hu, hvi, hui, fun w hw hwi => (hall w hw hwi).symm, e.symm⟩
  obtain ⟨u1, u2, une, hu1, hu2, hu1i, hu2i, uall, hu1k⟩ := xw
  obtain ⟨y1, y2, yne, hy1, hy2, hy1j, hy2j, yall, hy1k⟩ := yw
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
  have hyk : y1 k ≠ y2 k := lin_sep lin hy1 hy2 yne jk (hy1j.trans hy2j.symm)
  -- a second common neighbor is excluded
  have only (g : Coord) (gi : i ≠ g) (gj : j ≠ g) (u y : Word 6) (hu : u ∈ D) (hui : u i = a)
      (hy : y ∈ D) (hyj : y j = b) (e : u g = y g) : g = k ∧ u g = c :=
    hov (i, a) (j, b) g k (u g) c ij unused fx fy ⟨gi, u, hu, hui, rfl⟩
      ⟨gj, y, hy, hyj, e.symm⟩ hc.1 hc.2
  have hk22 : u2 k ≠ y2 k := fun e => huk (hu1k.trans (only k ik jk u2 y2 hu2 hu2i hy2 hy2j e).2.symm)
  have cross (u y : Word 6) (hu : u ∈ D) (hui : u i = a) (hy : y ∈ D) (hyj : y j = b) :
      u (σ 3) ≠ y (σ 3) := fun e => n3k (only (σ 3) n3i n3j u y hu hui hy hyj e).1.symm
  obtain ⟨L0, l0a, l0y1, l0y2⟩ := exists_perm_three a (y1 i) (y2 i) hy1i.symm hy2i.symm hyi
  obtain ⟨L1, l1u1, l1u2, l1b⟩ := exists_perm_three (u1 j) (u2 j) b huj hu1j hu2j
  obtain ⟨L2, l2u1, l2u2, l2y2⟩ := exists_perm_three (u1 k) (u2 k) (y2 k) huk
    (by rw [hu1k, ← hy1k]; exact hyk) hk22
  obtain ⟨L3, l3u1, l3u2, l3y1, l3y2⟩ := exists_perm_four (u1 (σ 3)) (u2 (σ 3)) (y1 (σ 3))
    (y2 (σ 3)) (lin_sep lin hu1 hu2 une n3i (hu1i.trans hu2i.symm))
    (cross u1 y1 hu1 hu1i hy1 hy1j) (cross u1 y2 hu1 hu1i hy2 hy2j)
    (cross u2 y1 hu2 hu2i hy1 hy1j) (cross u2 y2 hu2 hu2i hy2 hy2j)
    (lin_sep lin hy1 hy2 yne n3j (hy1j.trans hy2j.symm))
  have l2y1 : L2 (y1 k) = 0 := by rw [hy1k, ← hu1k, l2u1]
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
    (by rw [lab2, hσ2, l2y1]; decide) (by rw [lab3, l3y1]; decide))
  have w3 : decimalWord 2223 ∈ E := img y2 hy2 2223 (forall_coord
    (by rw [lab0, hσ0, l0y2]; decide) (by rw [lab1, hσ1, hy2j, l1b]; decide)
    (by rw [lab2, hσ2, l2y2]; decide) (by rw [lab3, l3y2]; decide))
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
  have rect (e f : Fin 6) (he : 3 ≤ e.val) (hf : 4 ≤ f.val) : Used E (2, e) (3, f) := by
    apply candidate_rectangle (renameDesign_saturated sat σ lab) (x := (0, 0)) (y := (1, 2))
      (j := 2) (k := 3) (a := e) (b := f)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) xy
    · exact (mem_candidates (by decide) (by decide)).2
        ⟨notX 2 3 (by rw [lab2, hσ2, l2u1]; decide) (by rw [lab2, hσ2, l2u2]; decide) e he,
         notY 2 3 (by rw [lab2, hσ2, l2y1]; decide) (by rw [lab2, hσ2, l2y2]; decide) e he⟩
    · exact (mem_candidates (by decide) (by decide)).2
        ⟨notX 3 4 (by rw [lab3, l3u1]; decide) (by rw [lab3, l3u2]; decide) f hf,
         notY 3 4 (by rw [lab3, l3y1]; decide) (by rw [lab3, l3y2]; decide) f hf⟩
  exact ⟨E, renameDesign_linear lin σ lab, renameDesign_saturated sat σ lab,
    (renameDesign_card σ lab D).trans size, rename_min min σ lab, symOneOverlap_rename hov σ lab,
    x2, fy2E, xy, w0, w1, w2, w3, rect⟩

theorem one_sorted {E : Design 6} (hE : OneShape E) :
    ∃ G : Design 6, OneShape G ∧
      (∀ (g : Coord) (a b : Fin 6), oneStarts g ≤ a.val → a < b → freq G (g, a) ≤ freq G (g, b)) ∧
      ∀ (g : Coord) (a b : Fin 6), oneStarts g ≤ a.val → a < b → freq G (g, a) = freq G (g, b) →
        firstDifferenceOrder (geometricIncidence G g) a b := by
  obtain ⟨p, fix, lin, sat, card, hfreq, hused, hwords, sorted, lexed⟩ :=
    sort_normalize hE.lin hE.sat oneStarts
  obtain ⟨s0, s1, s2, s3⟩ := oneStarts_vals
  have pf (g : Coord) (a : Fin 6) (h : a.val < oneStarts g) : p g a = a := fix g a h
  have keep (w : Word 6) (hw : w ∈ E) (h : ∀ g, (w g).val < oneStarts g) :=
    hwords w hw h
  refine ⟨_, ⟨lin, sat, card.trans hE.card, ?_, ?_, ?_, ?_, ?_,
    keep _ hE.w0 (by decide), keep _ hE.w1 (by decide), keep _ hE.w2 (by decide),
    keep _ hE.w3 (by decide), ?_⟩, sorted, lexed⟩
  · rintro ⟨g, a⟩
    rw [hfreq]
    exact hE.min _
  · exact symOneOverlap_rename hE.ov _ _
  · rw [hfreq, pf 0 0 (by rw [s0]; decide)]
    exact hE.x2
  · rw [hfreq, pf 1 2 (by rw [s1]; decide)]
    exact hE.y2
  · rw [hused, pf 0 0 (by rw [s0]; decide), pf 1 2 (by rw [s1]; decide)]
    exact hE.xy
  · intro c d hc hd
    rw [hused]
    have hc' := fixes_ge fix 2 c (by rw [s2]; exact hc)
    have hd' := fixes_ge fix 3 d (by rw [s3]; exact hd)
    rw [s2] at hc'
    rw [s3] at hd'
    exact hE.rect _ _ hc' hd'

theorem one_three_le_freq {G : Design 6} (hG : OneShape G) (d : Fin 6) (hd : 4 ≤ d.val) :
    3 ≤ freq G (3, d) := by
  have hne : (3, d).1 ≠ (2 : Coord) := (by decide : (3 : Coord) ≠ 2)
  rw [← card_neighbors hG.lin hne]
  have sub : ({3, 4, 5} : Finset (Fin 6)) ⊆ neighbors G (3, d) 2 := by
    intro e he
    rw [mem_neighbors hne]
    apply used_symm
    apply hG.rect e d _ hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide
  exact le_trans (by decide) (Finset.card_le_card sub)

theorem onePins_holds {G : Design 6} (hG : OneShape G) (v : ℕ → Bool)
    (core : ∀ x : Var 6, v (varNumber x) = (encode G).eval x)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) :
    ∀ c ∈ onePins, NumberedHolds v c := by
  have hP (p : PairKey 6) : v (pairNumber p) = (encode G).pair p := core (.pair p)
  have hW (w : Word 6) : v (wordNumber w) = (encode G).select w := core (.word w)
  have dpos (g : Coord) (a : Fin 6) (d : Fin 7) : 0 < degreeThresholdNumber g a d := by
    have := (degreeThresholdNumber_bounds g a d).1; omega
  have ppos (p : PairKey 6) : 0 < pairNumber p := by
    have := (pairNumber_bounds p).1; omega
  have rectU (c d : Fin 6) (hc : 3 ≤ c.val) (hd : 4 ≤ d.val) :
      NumberedHolds v [literal (pairNumber ⟨2, 3, by decide, c, d⟩) true] :=
    unit_holds (ppos _) ((hP _).trans ((pair_encode G _).2 (hG.rect c d hc hd)))
  have minU (g : Coord) (a : Fin 6) :
      NumberedHolds v [literal (degreeThresholdNumber g a 2) true] :=
    unit_holds (dpos _ _ _) ((deg g a 2).trans (decide_eq_true (hG.min (g, a))))
  have highU (d : Fin 6) (hd : 4 ≤ d.val) :
      NumberedHolds v [literal (degreeThresholdNumber 3 d 3) true] :=
    unit_holds (dpos _ _ _) ((deg 3 d 3).trans (decide_eq_true (one_three_le_freq hG d hd)))
  intro c hc
  simp only [onePins, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact unit_holds (dpos _ _ _) ((deg 1 2 3).trans
      (decide_eq_false (show ¬ (3 ≤ freq G (1, 2)) by have := hG.y2; omega)))
  · exact unit_holds (ppos _) ((hP _).trans (pair_false hG.xy))
  · exact wordUnit_of_mem G v hW hG.w2
  · exact wordUnit_of_mem G v hW hG.w3
  · exact rectU 3 4 (by decide) (by decide)
  · exact rectU 3 5 (by decide) (by decide)
  · exact rectU 4 4 (by decide) (by decide)
  · exact rectU 4 5 (by decide) (by decide)
  · exact rectU 5 4 (by decide) (by decide)
  · exact rectU 5 5 (by decide) (by decide)
  · exact minU 2 3
  · exact minU 2 4
  · exact minU 2 5
  · exact highU 4 (by decide)
  · exact highU 5 (by decide)

/-- **Geometry → CNF, single-overlap family** (archived `one` CNF without the
four group-1 anchor-order rows). -/
theorem one_geometry_model {D : Design 6} (lin : Linear D) (sat : Saturated D)
    (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (h1 : NoTwoOnOneSide D) (h2 : NoTwoSides D)
    (hone : ∃ (p : PairKey 6) (k : Coord) (a : Fin 6), UnusedLow D p ∧ Overlap D p k a) :
    ∃ v : ℕ → Bool, ∀ c ∈ oneCNF, NumberedHolds v c := by
  obtain ⟨p, k, c, low, hc⟩ := hone
  obtain ⟨E, hE⟩ := one_shape_exists lin sat size min (symOneOverlap_of h1 h2) p k c low hc
  obtain ⟨G, hG, sorted, lexed⟩ := one_sorted hE
  obtain ⟨v, core, deg, supp, count, excess⟩ := common_model hG.lin hG.sat hG.card hG.min
  have order : ∀ (g : Coord) (a b : Fin 6), (a, b) ∈ archiveMinTwoDegreeOrderPairs oneCodes g →
      ¬ (g = 1 ∧ a = 0 ∧ b = 1) → freq G (g, a) ≤ freq G (g, b) := by
    intro g a b hab skip
    rcases degreeOrderPairs_cases hab with ⟨h, lt⟩ | ⟨rfl, rfl, rfl⟩
    · exact sorted g a b h lt
    · exact absurd ⟨rfl, rfl, rfl⟩ skip
  have lexOK : ∀ (g : Coord) (a b : Fin 6), (a, b) ∈ familyLexPairs oneStarts g →
      freq G (g, a) ≤ freq G (g, b) ∧
        (freq G (g, a) = freq G (g, b) → firstDifferenceOrder (geometricIncidence G g) a b) := by
    intro g a b hab
    obtain ⟨h, lt⟩ := familyLexPairs_range hab
    exact ⟨sorted g a b h lt, lexed g a b h lt⟩
  have all := familyCNF_holds_skipAnchor hG.lin hG.sat hG.card hG.min oneCodes onePins .one
    oneStarts v core deg supp count excess hG.w0 hG.w1 hG.x2 order (onePins_holds hG v core deg)
    (oneInvariant_of hG.ov) lexOK
  refine ⟨v, fun c hc => ?_⟩
  obtain ⟨hm, hf⟩ := List.mem_filter.mp hc
  refine all c hm fun hin => ?_
  have : anchorOrderRows.contains c = true := List.contains_iff_mem.mpr hin
  simp only [this, Bool.not_true, Bool.false_eq_true] at hf

#print axioms symOneOverlap_of
#print axioms one_shape_exists
#print axioms one_sorted
#print axioms one_geometry_model

end LatinGap.PairEncoding.Families
