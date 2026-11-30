import DegOneValuation
import FamilyCNF

/-!
# Degree one at size 17: the exact clause list and its geometric validity

`degOneCNF pins` is the clause list written by `degone.py --pins …`, block by
block in physical order:

1. `archivedSupportPrefix` (saturation of every candidate word, then the typed
   support blocks of every pair) and `archiveProjectionCountBlock` (17 used
   pairs in the projection `(0,1)`), both unchanged from the archived encoders;
2. `excessBlock g` for `g = 0..3`: `∑ₐ (freq (g,a) - 1) = 11`;
3. the anchor unit `0000`;
4. `degreeBlock 1 g a`: exact unary thresholds of every label, with
   `freq (0,0) = 1`;
5. `leavesUsedRows`: two labels of frequency `≤ 1` in different groups are used;
6. `freeOrderRows`: labels `1..5` sorted by frequency in every group;
7. `partnerOrderRows`: `freq (1,0) ≤ freq (2,0) ≤ freq (3,0)`;
8. `leafPartnerRows`: labels `1..5` of groups `1..3` have frequency `≥ 2`;
9. `groupZeroRows`: a partner of frequency one forces labels `1..5` of group 0
   to have frequency `≥ 2`;
10. `rectRows`: the candidate-rectangle degree cuts;
11. `lexRows`: labels `a, a+1` (`a = 1..4`) of equal frequency have
    lexicographically ordered incidence rows (`sort_normalize`);
12. `extraDegreeRows`: the exact unary thresholds of every label, read off its
    used neighbours in each group other than itself and its archived degree
    partner (in a linear design a label of frequency `f` has exactly `f` used
    neighbours in every other group);
13. the case block `pins`.

`degOneCNF_holds` proves every row from the geometry of a normalized design.
-/

set_option maxHeartbeats 400000

namespace LatinGap.PairEncoding.DegreeOne
open LatinGap LatinGap.PairEncoding Finset

def thr (g : Coord) (a : Fin 6) (d : Fin 7) (b : Bool) : ℤ := literal (degreeThresholdNumber g a d) b

def excessRows : List (List ℤ) := (List.ofFn fun g : Coord => g).flatMap excessBlock

def degreeRows : List (List ℤ) :=
  (List.ofFn fun g : Coord => g).flatMap fun g =>
    (List.ofFn fun a : Fin 6 => a).flatMap fun a => degreeBlock 1 g a

def leavesUsedRows : List (List ℤ) :=
  archivedPairKeys.map fun p =>
    [literal (pairNumber p) true, thr p.i p.a 2 true, thr p.j p.b 2 true]

def freeOrderPairs : List (Fin 6 × Fin 6) := [(1, 2), (2, 3), (3, 4), (4, 5)]
def highLevels : List (Fin 7) := [2, 3, 4, 5, 6]
def freeLabels : List (Fin 6) := [1, 2, 3, 4, 5]
def partnerGroups : List Coord := [1, 2, 3]

def freeOrderRows : List (List ℤ) :=
  (List.ofFn fun g : Coord => g).flatMap fun g =>
    freeOrderPairs.flatMap fun ab => highLevels.map fun d => [thr g ab.1 d false, thr g ab.2 d true]

def partnerOrderRows : List (List ℤ) :=
  ([(1, 2), (2, 3)] : List (Coord × Coord)).flatMap fun gh =>
    highLevels.map fun d => [thr gh.1 0 d false, thr gh.2 0 d true]

def leafPartnerRows : List (List ℤ) :=
  partnerGroups.flatMap fun g => freeLabels.map fun a => [thr g a 2 true]

def groupZeroRows : List (List ℤ) :=
  partnerGroups.flatMap fun g => freeLabels.map fun a => [thr g 0 2 true, thr 0 a 2 true]

/-- Thresholds `(dx+1, dy+1, 6-dx-dy)` of the plain cut, `dx,dy ∈ 1..3`, target `≥ 2`. -/
def plainDegs : List (Fin 7 × Fin 7 × Fin 7) :=
  [(2, 2, 4), (2, 3, 3), (2, 4, 2), (3, 2, 3), (3, 3, 2), (4, 2, 2)]

/-- Thresholds `(dx+1, dy+1, 7-dx-dy)` of the shared-neighbour cut, target `≥ 2`. -/
def sharedDegs : List (Fin 7 × Fin 7 × Fin 7) :=
  [(2, 2, 5), (2, 3, 4), (2, 4, 3), (3, 2, 4), (3, 3, 3), (3, 4, 2), (4, 2, 3), (4, 3, 2)]

theorem plainDegs_sum : ∀ e ∈ plainDegs, e.1.val + e.2.1.val + e.2.2.val = 8 := by
  intro e he
  simp only [plainDegs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem sharedDegs_sum : ∀ e ∈ sharedDegs, e.1.val + e.2.1.val + e.2.2.val = 9 := by
  intro e he
  simp only [sharedDegs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def rectPlainClause (p : PairKey 6) (s : Opposite p.i p.j) (c : Fin 6)
    (e : Fin 7 × Fin 7 × Fin 7) : List ℤ :=
  [literal (pairNumber p) true,
   literal (pairNumber (orientPair p.i s.left s.il p.a c)) true,
   literal (pairNumber (orientPair p.j s.left s.jl p.b c)) true,
   thr p.i p.a e.1 true, thr p.j p.b e.2.1 true, thr s.left c e.2.2 true]

def rectSharedClause (p : PairKey 6) (s : Opposite p.i p.j) (c : Fin 6)
    (e : Fin 7 × Fin 7 × Fin 7) (t : Fin 6) : List ℤ :=
  [literal (pairNumber p) true,
   literal (pairNumber (orientPair p.i s.left s.il p.a c)) true,
   literal (pairNumber (orientPair p.j s.left s.jl p.b c)) true,
   thr p.i p.a e.1 true, thr p.j p.b e.2.1 true,
   literal (pairNumber (orientPair p.i s.right s.ir p.a t)) false,
   literal (pairNumber (orientPair p.j s.right s.jr p.b t)) false,
   thr s.left c e.2.2 true]

def rectCell (p : PairKey 6) (s : Opposite p.i p.j) (c : Fin 6) : List (List ℤ) :=
  plainDegs.map (rectPlainClause p s c) ++
    sharedDegs.flatMap fun e => singleLabels.map (rectSharedClause p s c e)

def rectRows : List (List ℤ) :=
  archivedCoordPairs.flatMap fun ij =>
    (opposites ij.val.1 ij.val.2).flatMap fun s =>
      singleLabels.flatMap fun a => singleLabels.flatMap fun b =>
        singleLabels.flatMap fun c => rectCell ⟨ij.val.1, ij.val.2, ij.prop, a, b⟩ s c

def lexRows : List (List ℤ) :=
  (List.ofFn fun g : Coord => g).flatMap fun g =>
    freeOrderPairs.flatMap fun ab =>
      (List.ofFn fun k : Fin 6 => k).flatMap fun k =>
        (List.range (2 ^ k.val)).flatMap fun bits =>
          (thresholdIndices 1).map fun d => archiveMinTwoLexClause g ab.1 ab.2 k bits d

/-- Ordered group pairs `(g, h)` with `h` neither `g` nor `degreePartner g`. -/
def extraGroupPairs : List {gh : Coord × Coord // gh.1 ≠ gh.2} :=
  [⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩,
   ⟨(2, 1), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(3, 1), by decide⟩, ⟨(3, 2), by decide⟩]

theorem extraGroupPairs_length : extraGroupPairs.length = 8 := rfl

/-- The six adjacency literals of `(g,a)` towards group `h` that rule out the pattern `pat`. -/
def extraBlocking (g h : Coord) (hgh : g ≠ h) (a : Fin 6) (pat : Fin 6 → Bool) : List ℤ :=
  List.ofFn fun b : Fin 6 => literal (pairNumber (orientPair g h hgh a b)) (!(pat b))

/-- Adjacency pattern `degreePattern t` towards `h` forces `freq (g,a) ≥ d ↔ d ≤ #pattern`. -/
def extraRow (gh : {gh : Coord × Coord // gh.1 ≠ gh.2}) (a : Fin 6) (t : ℕ) (d : Fin 7) :
    List ℤ :=
  extraBlocking gh.val.1 gh.val.2 gh.prop a (degreePattern t) ++
    [thr gh.val.1 a d (decide (d.val ≤ patternCount (degreePattern t)))]

def extraDegreeRows : List (List ℤ) :=
  extraGroupPairs.flatMap fun gh =>
    (List.ofFn fun a : Fin 6 => a).flatMap fun a =>
      (List.range 64).flatMap fun t => (thresholdIndices 1).map fun d => extraRow gh a t d

def degOneCNF (pins : List (List ℤ)) : List (List ℤ) :=
  archivedSupportPrefix ++ archiveProjectionCountBlock ++ excessRows ++ [[1]] ++ degreeRows ++
  leavesUsedRows ++ freeOrderRows ++ partnerOrderRows ++ leafPartnerRows ++ groupZeroRows ++
  rectRows ++ lexRows ++ extraDegreeRows ++ pins

/-! ## Geometry of the rectangle cuts -/

theorem rect_sum {D : Design 6} (lin : Linear D) (sat : Saturated D) (p : PairKey 6)
    (s : Opposite p.i p.j) (c : Fin 6) (hpair : ¬ Used D (p.i, p.a) (p.j, p.b))
    (hc1 : ¬ Used D (p.i, p.a) (s.left, c)) (hc2 : ¬ Used D (p.j, p.b) (s.left, c)) :
    6 ≤ freq D (s.left, c) + freq D (p.i, p.a) + freq D (p.j, p.b) := by
  have hc := (mem_candidates s.il s.jl).2 ⟨hc1, hc2⟩
  have low := card_candidates_lower lin (x := (p.i, p.a)) (y := (p.j, p.b)) s.ir s.jr
  have hall := card_candidates_le_freq lin s.different (fun b hb =>
    candidate_rectangle sat (ne_of_lt p.increasing) s.il s.ir s.jl s.jr s.different hpair hc hb)
  omega

theorem rect_sum_shared {D : Design 6} (lin : Linear D) (sat : Saturated D) (p : PairKey 6)
    (s : Opposite p.i p.j) (c t : Fin 6) (hpair : ¬ Used D (p.i, p.a) (p.j, p.b))
    (hc1 : ¬ Used D (p.i, p.a) (s.left, c)) (hc2 : ¬ Used D (p.j, p.b) (s.left, c))
    (ht1 : Used D (p.i, p.a) (s.right, t)) (ht2 : Used D (p.j, p.b) (s.right, t)) :
    7 ≤ freq D (s.left, c) + freq D (p.i, p.a) + freq D (p.j, p.b) := by
  have hc := (mem_candidates s.il s.jl).2 ⟨hc1, hc2⟩
  have low := card_candidates_shared lin s.ir s.jr ht1 ht2
  have hall := card_candidates_le_freq lin s.different (fun b hb =>
    candidate_rectangle sat (ne_of_lt p.increasing) s.il s.ir s.jl s.jr s.different hpair hc hb)
  omega

/-! ## Row validity -/

section Rows

variable {G : Design 6} (v : ℕ → Bool)

theorem thr_true (hT : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) {C : List ℤ} {g : Coord} {a : Fin 6} {d : Fin 7}
    (hm : thr g a d true ∈ C) (h : d.val ≤ freq G (g, a)) : NumberedHolds v C :=
  holds_literal_of_mem hm (by have := (degreeThresholdNumber_bounds g a d).1; omega)
    ((hT g a d).trans (decide_eq_true h))

theorem thr_false (hT : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) {C : List ℤ} {g : Coord} {a : Fin 6} {d : Fin 7}
    (hm : thr g a d false ∈ C) (h : ¬ d.val ≤ freq G (g, a)) : NumberedHolds v C :=
  holds_literal_of_mem hm (by have := (degreeThresholdNumber_bounds g a d).1; omega)
    ((hT g a d).trans (decide_eq_false h))

theorem pair_true (hP : ∀ p : PairKey 6, v (pairNumber p) = (encode G).pair p) {C : List ℤ} {p : PairKey 6} (hm : literal (pairNumber p) true ∈ C)
    (h : Used G (p.i, p.a) (p.j, p.b)) : NumberedHolds v C :=
  holds_literal_of_mem hm (by have := (pairNumber_bounds p).1; omega)
    ((hP p).trans ((pair_encode G p).2 h))

theorem pair_false (hP : ∀ p : PairKey 6, v (pairNumber p) = (encode G).pair p) {C : List ℤ} {p : PairKey 6} (hm : literal (pairNumber p) false ∈ C)
    (h : ¬ Used G (p.i, p.a) (p.j, p.b)) : NumberedHolds v C :=
  holds_literal_of_mem hm (by have := (pairNumber_bounds p).1; omega)
    ((hP p).trans (Bool.eq_false_iff.mpr (fun e => h ((pair_encode G p).1 e))))

theorem orient_true (hP : ∀ p : PairKey 6, v (pairNumber p) = (encode G).pair p) {C : List ℤ} {i j : Coord} {h : i ≠ j} {a b : Fin 6}
    (hm : literal (pairNumber (orientPair i j h a b)) true ∈ C)
    (u : Used G (i, a) (j, b)) : NumberedHolds v C :=
  holds_literal_of_mem hm (by have := (pairNumber_bounds (orientPair i j h a b)).1; omega)
    ((hP _).trans ((orientPair_used G i j h a b).2 u))

theorem orient_false (hP : ∀ p : PairKey 6, v (pairNumber p) = (encode G).pair p) {C : List ℤ} {i j : Coord} {h : i ≠ j} {a b : Fin 6}
    (hm : literal (pairNumber (orientPair i j h a b)) false ∈ C)
    (u : ¬ Used G (i, a) (j, b)) : NumberedHolds v C :=
  holds_literal_of_mem hm (by have := (pairNumber_bounds (orientPair i j h a b)).1; omega)
    ((hP _).trans (Bool.eq_false_iff.mpr (fun e => u ((orientPair_used G i j h a b).1 e))))

theorem rectPlain_holds (hP : ∀ p : PairKey 6, v (pairNumber p) = (encode G).pair p)
    (hT : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) (lin : Linear G) (sat : Saturated G) (p : PairKey 6)
    (s : Opposite p.i p.j) (c : Fin 6) (e : Fin 7 × Fin 7 × Fin 7)
    (he : e.1.val + e.2.1.val + e.2.2.val = 8) :
    NumberedHolds v (rectPlainClause p s c e) := by
  by_cases h1 : Used G (p.i, p.a) (p.j, p.b)
  · exact pair_true v hP (by simp [rectPlainClause]) h1
  by_cases h2 : Used G (p.i, p.a) (s.left, c)
  · exact orient_true v hP (h := s.il) (by simp [rectPlainClause]) h2
  by_cases h3 : Used G (p.j, p.b) (s.left, c)
  · exact orient_true v hP (h := s.jl) (by simp [rectPlainClause]) h3
  have sum := rect_sum lin sat p s c h1 h2 h3
  by_cases f1 : e.1.val ≤ freq G (p.i, p.a)
  · exact thr_true v hT (g := p.i) (a := p.a) (d := e.1) (by simp [rectPlainClause]) f1
  by_cases f2 : e.2.1.val ≤ freq G (p.j, p.b)
  · exact thr_true v hT (g := p.j) (a := p.b) (d := e.2.1) (by simp [rectPlainClause]) f2
  exact thr_true v hT (g := s.left) (a := c) (d := e.2.2) (by simp [rectPlainClause]) (by omega)

theorem rectShared_holds (hP : ∀ p : PairKey 6, v (pairNumber p) = (encode G).pair p)
    (hT : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) (lin : Linear G) (sat : Saturated G) (p : PairKey 6)
    (s : Opposite p.i p.j) (c : Fin 6) (e : Fin 7 × Fin 7 × Fin 7) (t : Fin 6)
    (he : e.1.val + e.2.1.val + e.2.2.val = 9) :
    NumberedHolds v (rectSharedClause p s c e t) := by
  by_cases h1 : Used G (p.i, p.a) (p.j, p.b)
  · exact pair_true v hP (by simp [rectSharedClause]) h1
  by_cases h2 : Used G (p.i, p.a) (s.left, c)
  · exact orient_true v hP (h := s.il) (by simp [rectSharedClause]) h2
  by_cases h3 : Used G (p.j, p.b) (s.left, c)
  · exact orient_true v hP (h := s.jl) (by simp [rectSharedClause]) h3
  by_cases h4 : Used G (p.i, p.a) (s.right, t)
  swap
  · exact orient_false v hP (h := s.ir) (by simp [rectSharedClause]) h4
  by_cases h5 : Used G (p.j, p.b) (s.right, t)
  swap
  · exact orient_false v hP (h := s.jr) (by simp [rectSharedClause]) h5
  have sum := rect_sum_shared lin sat p s c t h1 h2 h3 h4 h5
  by_cases f1 : e.1.val ≤ freq G (p.i, p.a)
  · exact thr_true v hT (g := p.i) (a := p.a) (d := e.1) (by simp [rectSharedClause]) f1
  by_cases f2 : e.2.1.val ≤ freq G (p.j, p.b)
  · exact thr_true v hT (g := p.j) (a := p.b) (d := e.2.1) (by simp [rectSharedClause]) f2
  exact thr_true v hT (g := s.left) (a := c) (d := e.2.2) (by simp [rectSharedClause]) (by omega)

/-- In a linear design, the used neighbours of `(g,a)` in any other group number `freq (g,a)`. -/
theorem patternCount_orient (lin : Linear G) (g h : Coord) (hgh : g ≠ h) (a : Fin 6) :
    patternCount (fun b => (encode G).pair (orientPair g h hgh a b)) = freq G (g, a) := by
  have he : (univ.filter fun b : Fin 6 => (encode G).pair (orientPair g h hgh a b) = true) =
      neighbors G (g, a) h := by
    ext b
    rw [mem_filter, mem_neighbors hgh, orientPair_used]
    simp only [mem_univ, true_and]
  unfold patternCount
  rw [he, card_neighbors lin hgh]

theorem extraRow_holds (hP : ∀ p : PairKey 6, v (pairNumber p) = (encode G).pair p)
    (hT : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) (lin : Linear G)
    (gh : {gh : Coord × Coord // gh.1 ≠ gh.2}) (a : Fin 6) (t : ℕ) (d : Fin 7) :
    NumberedHolds v (extraRow gh a t d) := by
  obtain ⟨⟨g, h⟩, hgh⟩ := gh
  by_cases hm : ∃ b, (encode G).pair (orientPair g h hgh a b) ≠ degreePattern t b
  · obtain ⟨b, hb⟩ := hm
    have he : v (pairNumber (orientPair g h hgh a b)) = !(degreePattern t b) := by
      rw [hP]
      revert hb
      cases (encode G).pair (orientPair g h hgh a b) <;> cases degreePattern t b <;> simp
    have hmem : literal (pairNumber (orientPair g h hgh a b)) (!(degreePattern t b)) ∈
        extraRow ⟨(g, h), hgh⟩ a t d :=
      List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨b, rfl⟩))
    exact holds_literal_of_mem hmem (by
      have := (pairNumber_bounds (orientPair g h hgh a b)).1
      omega) he
  · push Not at hm
    have hp : (fun b => (encode G).pair (orientPair g h hgh a b)) = degreePattern t := funext hm
    have hc : patternCount (degreePattern t) = freq G (g, a) :=
      hp ▸ patternCount_orient lin g h hgh a
    have hmem : thr g a d (decide (d.val ≤ patternCount (degreePattern t))) ∈
        extraRow ⟨(g, h), hgh⟩ a t d :=
      List.mem_append.mpr (.inr (List.mem_singleton_self _))
    apply holds_literal_of_mem hmem (by have := (degreeThresholdNumber_bounds g a d).1; omega)
    rw [hT, hc]

end Rows

theorem mem_freeOrderPairs {a b : Fin 6} (h : (a, b) ∈ freeOrderPairs) : 1 ≤ a.val ∧ a < b := by
  revert h; revert a b; decide

theorem mem_freeLabels {a : Fin 6} (h : a ∈ freeLabels) : a ≠ 0 := by
  revert h; revert a; decide

theorem mem_partnerGroups {g : Coord} (h : g ∈ partnerGroups) : g ≠ 0 := by
  revert h; revert g; decide

/-- Every row of `degOneCNF pins` holds in the common valuation of a normalized design. -/
theorem degOneCNF_holds {G : Design 6} (hG : Sorted G) (pins : List (List ℤ)) (v : ℕ → Bool)
    (core : ∀ x : Var 6, v (varNumber x) = (encode G).eval x)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a)))
    (supp : ∀ c ∈ archivedSupportPrefix, NumberedHolds v c)
    (count : ∀ c ∈ archiveProjectionCountBlock, NumberedHolds v c)
    (excess : ∀ g : Coord, ∀ c ∈ excessBlock g, NumberedHolds v c)
    (pinsOK : ∀ c ∈ pins, NumberedHolds v c) :
    ∀ c ∈ degOneCNF pins, NumberedHolds v c := by
  have hP (p : PairKey 6) : v (pairNumber p) = (encode G).pair p := core (.pair p)
  have hW (w : Word 6) : v (wordNumber w) = (encode G).select w := core (.word w)
  intro c hc
  simp only [degOneCNF, List.mem_append] at hc
  rcases hc with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact supp c h
  · exact count c h
  · obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp h
    exact excess g c hg
  · rw [List.mem_singleton.mp h]
    have e : wordNumber (fun _ => (0 : Fin 6)) = 1 := rfl
    have hz := hW (fun _ => (0 : Fin 6))
    rw [e] at hz
    exact holds_literal_of_mem (id := 1) (b := true) (by decide) (by decide)
      (hz.trans ((select_encode G _).mpr hG.zero))
  · obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hg
    apply degreeBlock_holds v 1 g a (freq G (g, a)) ?_ (deg g a) ?_ c ha
    · have e : (fun b => v (pairNumber (degreeNeighborPair g a b))) =
          fun b => (encode G).pair (degreeNeighborPair g a b) :=
        funext fun b => hP (degreeNeighborPair g a b)
      rw [e, patternCount_eq_freq hG.lin]
    · refine ⟨hG.pos (g, a), ?_⟩
      rintro ⟨rfl, rfl⟩
      exact hG.leaf
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    by_cases u : Used G (p.i, p.a) (p.j, p.b)
    · exact pair_true v hP (by simp) u
    by_cases f1 : 2 ≤ freq G (p.i, p.a)
    · exact thr_true v deg (d := 2) (by simp [thr]) f1
    by_cases f2 : 2 ≤ freq G (p.j, p.b)
    · exact thr_true v deg (d := 2) (by simp [thr]) f2
    exfalso
    have e1 : freq G (p.i, p.a) = 1 := by have := hG.pos (p.i, p.a); omega
    have e2 : freq G (p.j, p.b) = 1 := by have := hG.pos (p.j, p.b); omega
    exact u (Structure17.seventeen_leaves_used hG.lin hG.sat hG.card (ne_of_lt p.increasing) e1 e2)
  · obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨a, b⟩, hab, hd⟩ := List.mem_flatMap.mp hg
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hd
    obtain ⟨ha, lt⟩ := mem_freeOrderPairs hab
    have mono := hG.sorted g a b ha lt
    by_cases le : d.val ≤ freq G (g, a)
    · exact thr_true v deg (g := g) (a := b) (d := d) (by simp) (le.trans mono)
    · exact thr_false v deg (g := g) (a := a) (d := d) (by simp) le
  · obtain ⟨⟨g, h'⟩, hgh, hd⟩ := List.mem_flatMap.mp h
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hd
    have mono : freq G (g, 0) ≤ freq G (h', 0) := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hgh
      rcases hgh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hG.ord12
      · exact hG.ord23
    by_cases le : d.val ≤ freq G (g, 0)
    · exact thr_true v deg (g := h') (a := 0) (d := d) (by simp) (le.trans mono)
    · exact thr_false v deg (g := g) (a := 0) (d := d) (by simp) le
  · obtain ⟨g, hg, hga⟩ := List.mem_flatMap.mp h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hga
    refine thr_true v deg (g := g) (a := a) (d := 2) (by simp) ?_
    by_contra lt
    have e : freq G (g, a) = 1 := by have := hG.pos (g, a); omega
    exact mem_freeLabels ha (leaf_partner hG (mem_partnerGroups hg) e)
  · obtain ⟨g, hg, hga⟩ := List.mem_flatMap.mp h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hga
    by_cases f : 2 ≤ freq G (g, 0)
    · exact thr_true v deg (g := g) (a := 0) (d := 2) (by simp) f
    refine thr_true v deg (g := 0) (a := a) (d := 2) (by simp) ?_
    by_contra lt
    have e : freq G (g, 0) = 1 := by have := hG.pos (g, 0); omega
    have e' : freq G (0, a) = 1 := by have := hG.pos (0, a); omega
    exact mem_freeLabels ha (group0_unique hG (mem_partnerGroups hg) e e')
  · obtain ⟨ij, _, hs⟩ := List.mem_flatMap.mp h
    obtain ⟨s, _, ha⟩ := List.mem_flatMap.mp hs
    obtain ⟨a, _, hb⟩ := List.mem_flatMap.mp ha
    obtain ⟨b, _, hz⟩ := List.mem_flatMap.mp hb
    obtain ⟨z, _, hcell⟩ := List.mem_flatMap.mp hz
    rcases List.mem_append.mp hcell with hp | hs'
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      exact rectPlain_holds v hP deg hG.lin hG.sat ⟨ij.val.1, ij.val.2, ij.prop, a, b⟩ s z e
        (plainDegs_sum e he)
    · obtain ⟨e, he, ht⟩ := List.mem_flatMap.mp hs'
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp ht
      exact rectShared_holds v hP deg hG.lin hG.sat ⟨ij.val.1, ij.val.2, ij.prop, a, b⟩ s z e t
        (sharedDegs_sum e he)
  · obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨a, b⟩, hab, habc⟩ := List.mem_flatMap.mp hg
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp habc
    obtain ⟨bits, _, hbits⟩ := List.mem_flatMap.mp hk
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hbits
    obtain ⟨ha, lt⟩ := mem_freeOrderPairs hab
    exact Families.lexClause_holds hG.lin v core deg g a b k bits d (hG.sorted g a b ha lt)
      (hG.lexed g a b ha lt)
  · obtain ⟨gh, _, hgh⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hgh
    obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp ha
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
    exact extraRow_holds v hP deg hG.lin gh a t d
  · exact pinsOK c h

/-! ## Splitting on a literal (purely propositional) -/

/-- The formulas `degOneCNF pins` share the same body. -/
theorem mem_degOneCNF {pins : List (List ℤ)} {c : List ℤ} :
    c ∈ degOneCNF pins ↔ c ∈ degOneCNF [] ∨ c ∈ pins := by
  simp only [degOneCNF, List.mem_append, List.not_mem_nil, or_false]

/-- A formula with no model in either branch of a literal has no model. -/
theorem noModel_split (pins : List (List ℤ)) (l : ℤ) (hl : l ≠ 0)
    (pos : ¬ ∃ v : ℕ → Bool, ∀ c ∈ degOneCNF (pins ++ [[l]]), NumberedHolds v c)
    (neg : ¬ ∃ v : ℕ → Bool, ∀ c ∈ degOneCNF (pins ++ [[-l]]), NumberedHolds v c) :
    ¬ ∃ v : ℕ → Bool, ∀ c ∈ degOneCNF pins, NumberedHolds v c := by
  rintro ⟨v, hv⟩
  have base (c : List ℤ) (h : c ∈ degOneCNF [] ∨ c ∈ pins) : NumberedHolds v c :=
    hv c (mem_degOneCNF.mpr h)
  by_cases hb : v l.natAbs = decide (0 < l)
  · apply pos
    refine ⟨v, fun c hc => ?_⟩
    rcases mem_degOneCNF.mp hc with h | h
    · exact base c (.inl h)
    rcases List.mem_append.mp h with h | h
    · exact base c (.inr h)
    rw [List.mem_singleton.mp h]
    exact ⟨l, List.mem_singleton_self _, hl, hb⟩
  · apply neg
    refine ⟨v, fun c hc => ?_⟩
    rcases mem_degOneCNF.mp hc with h | h
    · exact base c (.inl h)
    rcases List.mem_append.mp h with h | h
    · exact base c (.inr h)
    rw [List.mem_singleton.mp h]
    refine ⟨-l, List.mem_singleton_self _, by omega, ?_⟩
    rw [Int.natAbs_neg]
    have e : decide (0 < -l) = !decide (0 < l) := by
      rcases lt_or_gt_of_ne hl with h | h
      · have h1 : 0 < -l := by omega
        have h2 : ¬ 0 < l := by omega
        rw [decide_eq_true h1, decide_eq_false h2]; rfl
      · have h1 : ¬ 0 < -l := by omega
        rw [decide_eq_false h1, decide_eq_true h]; rfl
    rw [e]
    cases hv' : v l.natAbs <;> cases hd : decide (0 < l) <;> simp_all

#print axioms noModel_split
#print axioms rect_sum
#print axioms rect_sum_shared
#print axioms degOneCNF_holds

end LatinGap.PairEncoding.DegreeOne
