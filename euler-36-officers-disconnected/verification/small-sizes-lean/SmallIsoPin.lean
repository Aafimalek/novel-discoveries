import SmallAllThr

/-!
# Minimum frequency one, isolated anchor word, frequencies three: pinning three words

Case `IsoCube`: `f(3,0) ≤ 1` (with coordinates sorted, all four labels `(g,0)` then have
frequency one, so `(0,0,0,0)` is an isolated word) and every nonzero label of coordinates
`0, 1, 2` has frequency three.  Permuting the nonzero values of coordinates `0, 1, 2`
then preserves the whole normalization (`iso_relabel`).  Using such permutations we may
assume (`exists_pinned`) that `(1,1,1,1)`, some `(1,2,2,x)` and some `(1,3,3,y)` are words.
`validC_of_isoPin` turns a refutation of the cube plus these pinned unit clauses into the
validity of the negated cube.
-/

namespace LatinGap.Small

open Finset

variable {D : Design 6}

/-- The isolated case with all nonzero labels of coordinates `0, 1, 2` of frequency three. -/
def IsoCube (D : Design 6) : Prop :=
  freq D (3, 0) ≤ 1 ∧ ∀ g : Coord, g ≠ 3 → ∀ a : Fin 6, a ≠ 0 → freq D (g, a) = 3

/-- The three pinned words. -/
def Pinned (D : Design 6) : Prop :=
  (![1, 1, 1, 1] : Word 6) ∈ D ∧ (∃ x : Fin 6, (![1, 2, 2, x] : Word 6) ∈ D) ∧
    ∃ y : Fin 6, (![1, 3, 3, y] : Word 6) ∈ D

/-- The anchor word `(0,0,0,0)`. -/
def anchorW : Word 6 := fun i : Coord => if i = 0 then (0 : Fin 6) else 0

/-! ## Relabelling nonzero values of coordinates 0, 1, 2 -/

theorem iso_relabel {N : ℕ} (H : Hyp D N 1) (hC : CoordSorted D) (hI : IsoCube D)
    (σ : Coord → Equiv.Perm (Fin 6)) (h0 : ∀ g, σ g 0 = 0) (h3 : σ 3 = 1) :
    Hyp (relabel σ D) N 1 ∧ CoordSorted (relabel σ D) ∧ IsoCube (relabel σ D) := by
  have hs0 (g : Coord) : (σ g).symm 0 = 0 := by
    rw [Equiv.symm_apply_eq]; exact (h0 g).symm
  have hsne (g : Coord) (a : Fin 6) (ha : a ≠ 0) : (σ g).symm a ≠ 0 := by
    intro e; apply ha; rw [Equiv.symm_apply_eq] at e; rw [e, h0]
  have hf (g : Coord) (a : Fin 6) : freq (relabel σ D) (g, a) = freq D (g, (σ g).symm a) :=
    freq_relabel σ D g a
  have hf0 (g : Coord) : freq (relabel σ D) (g, 0) = freq D (g, 0) := by rw [hf, hs0]
  have hf3 (a : Fin 6) : freq (relabel σ D) (3, a) = freq D (3, a) := by
    rw [hf, h3]; rfl
  have hfI (g : Coord) (hg : g ≠ 3) (a : Fin 6) (ha : a ≠ 0) :
      freq (relabel σ D) (g, a) = 3 := by
    rw [hf]; exact hI.2 g hg _ (hsne g a ha)
  have hnz (a b : Fin 6) (ha : 1 ≤ a.val) (hab : a ≤ b) : a ≠ 0 ∧ b ≠ 0 := by
    have := Fin.le_iff_val_le_val.mp hab
    exact ⟨fun e => by rw [e] at ha; simp at ha, fun e => by rw [e] at this; simp at this; omega⟩
  refine ⟨⟨linear_relabel H.linear, saturated_relabel H.saturated,
    (card_relabel σ D).trans H.card, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨fun x => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show x = (x.1, x.2) from rfl, hf]; exact H.normal.minFreq _
    · rw [hf0]; exact H.normal.anchor
    · intro k hk
      have hk0 : k = 0 := Fin.ext (by omega)
      subst hk0
      apply mem_relabel.mpr
      convert H.normal.anchorWords 0 (by norm_num) using 1
      funext i
      simp [hs0]
    · intro a b ha hab
      obtain ⟨ha0, hb0⟩ := hnz a b ha hab
      rw [hfI 0 (by decide) a ha0, hfI 0 (by decide) b hb0]
    · intro g hg a b ha hab
      by_cases hg3 : g = 3
      · subst hg3; rw [hf3, hf3]; exact H.normal.sortG 3 hg a b ha hab
      · obtain ⟨ha0, hb0⟩ := hnz a b ha hab
        rw [hfI g hg3 a ha0, hfI g hg3 b hb0]
    · intro a b hb hab
      have : a = b := Fin.ext (by have := Fin.le_iff_val_le_val.mp hab; omega)
      rw [this]
  · unfold CoordSorted; rw [hf0, hf0, hf0]; exact hC
  · rw [hf0]; exact hI.1
  · exact hfI

/-- In the isolated case every word other than the anchor word avoids the labels `(g,0)`. -/
theorem iso_nonzero {N : ℕ} (H : Hyp D N 1) (hC : CoordSorted D) (hI : IsoCube D)
    {u : Word 6} (hu : u ∈ D) (hne : u ≠ anchorW) (g : Coord) : u g ≠ 0 := by
  classical
  have hm : ∀ x, 1 ≤ freq D x := H.normal.minFreq
  have hf1 : freq D (g, 0) = 1 := by
    have a0 := H.normal.anchor
    have c1 := hC.1; have c2 := hC.2; have c3 := hI.1
    have m1 := hm (1, 0); have m2 := hm (2, 0); have m3 := hm (3, 0)
    fin_cases g <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  have hw : anchorW ∈ D := H.normal.anchorWords 0 (by norm_num)
  intro hug
  have hmem : anchorW ∈ incident D (g, 0) := mem_filter.mpr ⟨hw, by simp [anchorW]⟩
  obtain ⟨w, hw'⟩ := card_eq_one.mp hf1
  have hu' : u ∈ incident D (g, 0) := mem_filter.mpr ⟨hu, hug⟩
  rw [hw'] at hmem hu'
  exact hne ((mem_singleton.mp hu').trans (mem_singleton.mp hmem).symm)

/-- A permutation with `p ↦ 2`, `q ↦ 3` fixing `0` and `1`. -/
def perm23 (p q : Fin 6) : Equiv.Perm (Fin 6) :=
  Equiv.swap 3 ((Equiv.swap 2 p) q) * Equiv.swap 2 p

theorem perm23_spec : ∀ p q : Fin 6, p ≠ 0 → p ≠ 1 → q ≠ 0 → q ≠ 1 → p ≠ q →
    perm23 p q p = 2 ∧ perm23 p q q = 3 ∧ perm23 p q 0 = 0 ∧ perm23 p q 1 = 1 := by
  decide

theorem exists_pinned {N : ℕ} (H : Hyp D N 1) (hC : CoordSorted D) (hI : IsoCube D) :
    ∃ D' : Design 6, Hyp D' N 1 ∧ CoordSorted D' ∧ IsoCube D' ∧ Pinned D' := by
  classical
  -- step 1: a word through (3,1) becomes (1,1,1,1)
  obtain ⟨u, hu⟩ : ∃ u, u ∈ incident D (3, 1) :=
    card_pos.mp (lt_of_lt_of_le (by norm_num) (H.normal.minFreq (3, 1)))
  obtain ⟨huD, hu3⟩ := mem_filter.mp hu
  have hu3' : u 3 = 1 := hu3
  have hun (g : Coord) : u g ≠ 0 :=
    iso_nonzero H hC hI huD (fun e => by rw [e] at hu3'; simp [anchorW] at hu3') g
  let σ : Coord → Equiv.Perm (Fin 6) := fun g => if g = 3 then 1 else Equiv.swap 1 (u g)
  have hσ0 (g : Coord) : σ g 0 = 0 := by
    by_cases hg : g = 3
    · simp [σ, hg]
    · simp only [σ, hg, ↓reduceIte]
      exact Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm (hun g))
  have hσ3 : σ 3 = 1 := by simp [σ]
  obtain ⟨H1, hC1, hI1⟩ := iso_relabel H hC hI σ hσ0 hσ3
  have h1111 : (![1, 1, 1, 1] : Word 6) ∈ relabel σ D := by
    convert map_mem_relabel (σ := σ) huD using 1
    funext i
    fin_cases i
    · simp [σ]
    · simp [σ]
    · simp [σ]
    · simp [σ, hu3']
  set D1 := relabel σ D with hD1
  -- step 2: the two other words through (0,1)
  have hcard : (incident D1 (0, 1)).card = 3 := hI1.2 0 (by decide) 1 (by decide)
  have hm1 : (![1, 1, 1, 1] : Word 6) ∈ incident D1 (0, 1) := mem_filter.mpr ⟨h1111, rfl⟩
  have hcard2 : ((incident D1 (0, 1)).erase ![1, 1, 1, 1]).card = 2 := by
    rw [card_erase_of_mem hm1, hcard]
  obtain ⟨v, v', hvv, hpair⟩ := card_eq_two.mp hcard2
  have hv : v ∈ (incident D1 (0, 1)).erase ![1, 1, 1, 1] := by rw [hpair]; simp
  have hv' : v' ∈ (incident D1 (0, 1)).erase ![1, 1, 1, 1] := by rw [hpair]; simp
  obtain ⟨hv1, hvI⟩ := mem_erase.mp hv
  obtain ⟨hv'1, hv'I⟩ := mem_erase.mp hv'
  obtain ⟨hvD, hv0⟩ := mem_filter.mp hvI
  obtain ⟨hv'D, hv'0⟩ := mem_filter.mp hv'I
  have hv0' : v 0 = 1 := hv0
  have hv'0' : v' 0 = 1 := hv'0
  have hvn (g : Coord) : v g ≠ 0 :=
    iso_nonzero H1 hC1 hI1 hvD (fun e => by rw [e] at hv0'; simp [anchorW] at hv0') g
  have hv'n (g : Coord) : v' g ≠ 0 :=
    iso_nonzero H1 hC1 hI1 hv'D (fun e => by rw [e] at hv'0'; simp [anchorW] at hv'0') g
  -- linearity: v, v' and (1,1,1,1) pairwise differ outside coordinate 0
  have hlin (x y : Word 6) (hx : x ∈ D1) (hy : y ∈ D1) (hxy : x ≠ y) (h0 : x 0 = y 0)
      (g : Coord) (hg : g ≠ 0) : x g ≠ y g :=
    fun e => hxy (H1.linear hx hy (i := 0) (j := g) (Ne.symm hg) h0 e)
  have hv1g (g : Coord) (hg : g ≠ 0) : v g ≠ 1 := by
    have := hlin v _ hvD h1111 hv1 (by rw [hv0']; rfl) g hg
    intro e; apply this; rw [e]; fin_cases g <;> first | exact absurd rfl hg | rfl
  have hv'1g (g : Coord) (hg : g ≠ 0) : v' g ≠ 1 := by
    have := hlin v' _ hv'D h1111 hv'1 (by rw [hv'0']; rfl) g hg
    intro e; apply this; rw [e]; fin_cases g <;> first | exact absurd rfl hg | rfl
  have hvv'g (g : Coord) (hg : g ≠ 0) : v g ≠ v' g :=
    hlin v v' hvD hv'D hvv (by rw [hv0', hv'0']) g hg
  let τ : Coord → Equiv.Perm (Fin 6) := fun g =>
    if g = 1 then perm23 (v 1) (v' 1) else if g = 2 then perm23 (v 2) (v' 2) else 1
  have hτ (g : Coord) (hg : g = 1 ∨ g = 2) : τ g = perm23 (v g) (v' g) := by
    rcases hg with rfl | rfl <;> simp [τ]
  have hspec (g : Coord) (hg : g = 1 ∨ g = 2) :=
    perm23_spec (v g) (v' g) (hvn g) (hv1g g (by rcases hg with rfl | rfl <;> decide))
      (hv'n g) (hv'1g g (by rcases hg with rfl | rfl <;> decide))
      (hvv'g g (by rcases hg with rfl | rfl <;> decide))
  have hτ0 (g : Coord) : τ g 0 = 0 := by
    by_cases h1 : g = 1
    · rw [hτ g (Or.inl h1)]; exact (hspec g (Or.inl h1)).2.2.1
    · by_cases h2 : g = 2
      · rw [hτ g (Or.inr h2)]; exact (hspec g (Or.inr h2)).2.2.1
      · simp [τ, h1, h2]
  have hτ1 (g : Coord) : τ g 1 = 1 := by
    by_cases h1 : g = 1
    · rw [hτ g (Or.inl h1)]; exact (hspec g (Or.inl h1)).2.2.2
    · by_cases h2 : g = 2
      · rw [hτ g (Or.inr h2)]; exact (hspec g (Or.inr h2)).2.2.2
      · simp [τ, h1, h2]
  have hτ3 : τ 3 = 1 := by simp [τ]
  obtain ⟨H2, hC2, hI2⟩ := iso_relabel H1 hC1 hI1 τ hτ0 hτ3
  refine ⟨relabel τ D1, H2, hC2, hI2, ?_, ⟨v 3, ?_⟩, ⟨v' 3, ?_⟩⟩
  · convert map_mem_relabel (σ := τ) h1111 using 1
    funext i
    fin_cases i <;> simp [hτ1]
  · convert map_mem_relabel (σ := τ) hvD using 1
    funext i
    fin_cases i
    · simp [hτ1, hv0']
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      rw [hτ 1 (Or.inl rfl)]; exact (hspec 1 (Or.inl rfl)).1.symm
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hτ 2 (Or.inr rfl)]; exact (hspec 2 (Or.inr rfl)).1.symm
    · simp [τ]
  · convert map_mem_relabel (σ := τ) hv'D using 1
    funext i
    fin_cases i
    · simp [hτ1, hv'0']
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      rw [hτ 1 (Or.inl rfl)]; exact (hspec 1 (Or.inl rfl)).2.1.symm
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hτ 2 (Or.inr rfl)]; exact (hspec 2 (Or.inr rfl)).2.1.symm
    · simp [τ]

/-! ## Clauses -/

/-- The cube of the case: `¬T(3,0,2)` and `f(g,a) = 3` for `g < 3`, `1 ≤ a ≤ 5`. -/
def isoCube : List Sat.Literal :=
  [.neg (tIdx 3 0 2),
   .pos (tIdx 0 1 3), .neg (tIdx 0 1 4), .pos (tIdx 0 2 3), .neg (tIdx 0 2 4),
   .pos (tIdx 0 3 3), .neg (tIdx 0 3 4), .pos (tIdx 0 4 3), .neg (tIdx 0 4 4),
   .pos (tIdx 0 5 3), .neg (tIdx 0 5 4),
   .pos (tIdx 1 1 3), .neg (tIdx 1 1 4), .pos (tIdx 1 2 3), .neg (tIdx 1 2 4),
   .pos (tIdx 1 3 3), .neg (tIdx 1 3 4), .pos (tIdx 1 4 3), .neg (tIdx 1 4 4),
   .pos (tIdx 1 5 3), .neg (tIdx 1 5 4),
   .pos (tIdx 2 1 3), .neg (tIdx 2 1 4), .pos (tIdx 2 2 3), .neg (tIdx 2 2 4),
   .pos (tIdx 2 3 3), .neg (tIdx 2 3 4), .pos (tIdx 2 4 3), .neg (tIdx 2 4 4),
   .pos (tIdx 2 5 3), .neg (tIdx 2 5 4)]

theorem isoCube_of_lits (h : ∀ l ∈ isoCube, LitTrue (val D) l) : IsoCube D := by
  refine ⟨?_, fun g hg a ha => ?_⟩
  · have h1 := h (.neg (tIdx 3 0 2)) (by simp [isoCube])
    simp only [LitTrue] at h1
    rw [val_thr 3 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at h1
    have e : (f4 3, f6 0) = ((3 : Coord), (0 : Fin 6)) := rfl
    rw [e] at h1; omega
  · have key : ∀ g' < 3, ∀ a', 1 ≤ a' → a' < 6 →
        Sat.Literal.pos (tIdx g' a' 3) ∈ isoCube ∧ Sat.Literal.neg (tIdx g' a' 4) ∈ isoCube := by
      intro g' hg' a' ha1 ha6
      interval_cases g' <;> interval_cases a' <;> simp [isoCube, tIdx]
    have hg3 : g.val < 3 := by
      have := g.2; have : g.val ≠ 3 := fun e => hg (Fin.ext e); omega
    have ha1 : 1 ≤ a.val := by
      rcases Nat.eq_zero_or_pos a.val with e | e
      · exact absurd (Fin.ext e) ha
      · exact e
    obtain ⟨m3, m4⟩ := key g.val hg3 a.val ha1 a.2
    have t3 := h _ m3
    have t4 := h _ m4
    simp only [LitTrue] at t3 t4
    rw [val_thr _ _ _ (by omega) a.2 (by norm_num) (by norm_num), f4_val, f6_val] at t3 t4
    omega

theorem lits_of_isoCube (hI : IsoCube D) : ∀ l ∈ isoCube, LitTrue (val D) l := by
  have hne (g a : ℕ) (hg : g < 3) (ha1 : 1 ≤ a) (ha : a < 6) :
      f4 g ≠ 3 ∧ f6 a ≠ 0 := by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := congrArg Fin.val e
      rw [f4_val_lt g (by omega)] at this
      simp at this
      omega
    · have := congrArg Fin.val e
      rw [f6_val_lt a ha] at this
      simp at this
      omega
  have pos3 (g a : ℕ) (hg : g < 3) (ha1 : 1 ≤ a) (ha : a < 6) :
      LitTrue (val D) (.pos (tIdx g a 3)) := by
    show val D (tIdx g a 3)
    rw [val_thr _ _ _ (by omega) ha (by norm_num) (by norm_num)]
    obtain ⟨h1, h2⟩ := hne g a hg ha1 ha
    rw [hI.2 _ h1 _ h2]
  have neg4 (g a : ℕ) (hg : g < 3) (ha1 : 1 ≤ a) (ha : a < 6) :
      LitTrue (val D) (.neg (tIdx g a 4)) := by
    show ¬ val D (tIdx g a 4)
    rw [val_thr _ _ _ (by omega) ha (by norm_num) (by norm_num)]
    obtain ⟨h1, h2⟩ := hne g a hg ha1 ha
    rw [hI.2 _ h1 _ h2]
    omega
  have neg302 : LitTrue (val D) (.neg (tIdx 3 0 2)) := by
    show ¬ val D (tIdx 3 0 2)
    rw [val_thr 3 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have e : (f4 3, f6 0) = ((3 : Coord), (0 : Fin 6)) := rfl
    rw [e]; have := hI.1; omega
  intro l hl
  simp only [isoCube, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals first
    | exact neg302
    | exact pos3 _ _ (by norm_num) (by norm_num) (by norm_num)
    | exact neg4 _ _ (by norm_num) (by norm_num) (by norm_num)

/-- The pinned unit clauses: `W(1,1,1,1)` and the pairs of `(1,2,2,·)`, `(1,3,3,·)`. -/
def pinClauses : List (List Sat.Literal) :=
  [[.pos 259], [.pos 1304], [.pos 1340], [.pos 1418], [.pos 1305], [.pos 1341], [.pos 1425]]

def chkPin (c : List Sat.Literal) : Bool := pinClauses.any (clEqb c)

theorem chkPin_sound (hP : Pinned D) {c : List Sat.Literal} (h : chkPin c = true) :
    (val D).satisfies c := by
  obtain ⟨h1, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hP
  obtain ⟨c', hc', he⟩ := List.any_eq_true.mp h
  rw [clEqb_eq he]
  have used (w : Word 6) (hw : w ∈ D) (i j : Coord) (hij : i ≠ j) :
      Used D (i, w i) (j, w j) := ⟨hij, w, hw, rfl, rfl⟩
  have pv (p a b : ℕ) (hp : p < 6) (ha : a < 6) (hb : b < 6)
      (hU : Used D (f4 (pI p), f6 a) (f4 (pJ p), f6 b)) : val D (pIdx p a b) :=
    (val_pair p a b hp ha hb).mpr hU
  simp only [pinClauses, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply lit_pos (i := 259) (by simp)
    show val D 259
    rw [val_word 259 (by norm_num)]
    convert h1 using 1
    funext i; fin_cases i <;> rfl
  · exact lit_pos (i := pIdx 0 1 2) (by simp [pIdx]) (pv 0 1 2 (by norm_num) (by norm_num)
      (by norm_num) (used _ hx 0 1 (by decide)))
  · exact lit_pos (i := pIdx 1 1 2) (by simp [pIdx]) (pv 1 1 2 (by norm_num) (by norm_num)
      (by norm_num) (used _ hx 0 2 (by decide)))
  · exact lit_pos (i := pIdx 3 2 2) (by simp [pIdx]) (pv 3 2 2 (by norm_num) (by norm_num)
      (by norm_num) (used _ hx 1 2 (by decide)))
  · exact lit_pos (i := pIdx 0 1 3) (by simp [pIdx]) (pv 0 1 3 (by norm_num) (by norm_num)
      (by norm_num) (used _ hy 0 1 (by decide)))
  · exact lit_pos (i := pIdx 1 1 3) (by simp [pIdx]) (pv 1 1 3 (by norm_num) (by norm_num)
      (by norm_num) (used _ hy 0 2 (by decide)))
  · exact lit_pos (i := pIdx 3 3 3) (by simp [pIdx]) (pv 3 3 3 (by norm_num) (by norm_num)
      (by norm_num) (used _ hy 1 2 (by decide)))

/-- A refutation of the cube with the pinned clauses proves the negated cube. -/
theorem validC_of_isoPin {N : ℕ} {ok : List Sat.Literal → Bool}
    (hok : ∀ c, ok c = true → ValidC N c) (f : Sat.Fmla) (hf : f.proof [])
    (hall : f.all (fun c => (ok c || chkPin c) || unitOf isoCube c) = true) :
    ValidC N (isoCube.map Sat.Literal.negate) := by
  intro D H hC
  by_contra hneg
  have hcube : ∀ l ∈ isoCube, LitTrue (val D) l := by
    intro l hl
    by_contra hl'
    exact hneg (satisfies_of_mem (List.mem_map_of_mem hl) (litTrue_negate hl'))
  obtain ⟨D', H', hC', hI', hP'⟩ := exists_pinned H hC (isoCube_of_lits hcube)
  have hcube' := lits_of_isoCube hI'
  refine hf (val D') ⟨fun c hc => ?_⟩
  have h := List.all_eq_true.mp hall c hc
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact hok c h D' H' hC'
  · exact chkPin_sound hP' h
  · rcases c with _ | ⟨l, _ | ⟨l2, t⟩⟩
    · exact absurd h (by simp [unitOf])
    · obtain ⟨l', hl', he⟩ := List.any_eq_true.mp (show isoCube.any (litEqb l) = true from h)
      rw [litEqb_eq he]
      exact satisfies_of_mem (List.mem_singleton_self _) (hcube' l' hl')
    · exact absurd h (by simp [unitOf])

end LatinGap.Small

#print axioms LatinGap.Small.exists_pinned
#print axioms LatinGap.Small.validC_of_isoPin
