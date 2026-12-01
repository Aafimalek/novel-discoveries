import FamilyCNF

/-!
# All-group degree rows

In a linear design a label `(g,a)` of frequency `f` has exactly `f` used neighbours in every
other group `h` (`card_neighbors`).  The archived encoders tie the threshold variables of
`(g,a)` to its adjacency towards one group only (the degree partner: `0 ↔ 1`, `2 → 0`,
`3 → 0`).  `extraDegreeRows` adds the same truth-table rows towards every other group:
for an adjacency pattern `t` of `(g,a)` towards `h` and `d = 1..6`, the row says
`pattern t → (freq (g,a) ≥ d ↔ d ≤ popcount t)`.

`extraDegreeRows_holds` proves every row for the numbered valuation of any linear design.
The definitions are those of `DegOneCNF` (`extraGroupPairs`, `extraRow`, `extraDegreeRows`),
restated in this namespace so the strengthened size-17 formulas do not depend on the
degree-one modules.
-/

set_option maxHeartbeats 400000

namespace LatinGap.PairEncoding.Strengthen
open LatinGap LatinGap.PairEncoding Finset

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
    [literal (degreeThresholdNumber gh.val.1 a d)
      (decide (d.val ≤ patternCount (degreePattern t)))]

def extraDegreeRows : List (List ℤ) :=
  extraGroupPairs.flatMap fun gh =>
    (List.ofFn fun a : Fin 6 => a).flatMap fun a =>
      (List.range 64).flatMap fun t => (thresholdIndices 1).map fun d => extraRow gh a t d

section Rows

variable {G : Design 6} (v : ℕ → Bool)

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
    have hmem : literal (degreeThresholdNumber g a d)
        (decide (d.val ≤ patternCount (degreePattern t))) ∈ extraRow ⟨(g, h), hgh⟩ a t d :=
      List.mem_append.mpr (.inr (List.mem_singleton_self _))
    apply holds_literal_of_mem hmem (by have := (degreeThresholdNumber_bounds g a d).1; omega)
    rw [hT, hc]

/-- Every all-group degree row holds for the numbered valuation of a linear design. -/
theorem extraDegreeRows_holds (lin : Linear G)
    (core : ∀ x : Var 6, v (varNumber x) = (encode G).eval x)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) :
    ∀ c ∈ extraDegreeRows, NumberedHolds v c := by
  intro c hc
  obtain ⟨gh, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨a, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨t, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
  exact extraRow_holds v (fun p => core (.pair p)) deg lin gh a t d

end Rows

/-- Membership of one row, named by its recipe `(k, a, t, d)` (used by generated bands). -/
theorem extraDegree_mem {c : List ℤ} (k : Fin 8) (a : Fin 6) (t : ℕ) (ht : t < 64) (d : Fin 7)
    (hd : 1 ≤ d.val)
    (e : extraRow (extraGroupPairs.get (k.cast extraGroupPairs_length.symm)) a t d = c) :
    c ∈ extraDegreeRows := by
  apply List.mem_flatMap.mpr
  refine ⟨_, List.get_mem _ (k.cast extraGroupPairs_length.symm), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨t, List.mem_range.mpr ht, ?_⟩
  apply List.mem_map.mpr
  refine ⟨d, ?_, e⟩
  exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨d, rfl⟩, decide_eq_true hd⟩

/-- A strengthened formula: `F` followed by the all-group degree rows. -/
def withExtra (F : List (List ℤ)) : List (List ℤ) := F ++ extraDegreeRows

theorem mem_withExtra_left {F : List (List ℤ)} {c : List ℤ} (h : c ∈ F) : c ∈ withExtra F :=
  List.mem_append_left _ h

theorem mem_withExtra_right {F : List (List ℤ)} {c : List ℤ} (h : c ∈ extraDegreeRows) :
    c ∈ withExtra F :=
  List.mem_append_right _ h

/-- A model of `F` for a linear design's numbered valuation is a model of `withExtra F`. -/
theorem withExtra_holds {G : Design 6} {F : List (List ℤ)} (v : ℕ → Bool) (lin : Linear G)
    (core : ∀ x : Var 6, v (varNumber x) = (encode G).eval x)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a)))
    (hF : ∀ c ∈ F, NumberedHolds v c) : ∀ c ∈ withExtra F, NumberedHolds v c := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hF c h
  · exact extraDegreeRows_holds v lin core deg c h

#print axioms extraDegreeRows_holds
#print axioms extraDegree_mem
#print axioms withExtra_holds

end LatinGap.PairEncoding.Strengthen
