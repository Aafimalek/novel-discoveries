import FamilyRename

/-!
# Clause lists of the non-all-used size-17 formulas and their geometric validity

`familyCNF codes pins case starts` follows the physical block order of
`order17-exact/*/sources/min2_f17.py` for a non-`allused` case: the anchored
base (support prefix, projection counter, anchors, degree thresholds, degree
order), the repeated saturation clauses, the four degree-excess counters, the
case block `pins`, the candidate-rectangle cuts, the overlap block of `case`,
and the free-label lexicographic clauses starting at `starts g`.

`familyCNF_holds` proves that the numbered valuation of an actual design
satisfies every clause, given the geometric facts that justify each block.
-/

set_option maxHeartbeats 400000

namespace LatinGap.PairEncoding.Families
open LatinGap LatinGap.PairEncoding

def familyLexPairs (starts : Coord → ℕ) (g : Coord) : List (Fin 6 × Fin 6) :=
  (List.range (5 - starts g)).attach.map fun ⟨r, hr⟩ =>
    have h : r < 5 - starts g := List.mem_range.mp hr
    (⟨starts g + r, by omega⟩, ⟨starts g + r + 1, by omega⟩)

def familyLex (starts : Coord → ℕ) : List (List ℤ) :=
  (List.ofFn fun g : Coord => g).flatMap fun g =>
    (familyLexPairs starts g).flatMap fun (a, b) => archiveMinTwoLexRow g a b

def familyCNF (codes : List ℕ) (pins : List (List ℤ)) (case : OverlapCase)
    (starts : Coord → ℕ) : List (List ℤ) :=
  archivedSupportPrefix ++ archiveProjectionCountBlock ++ archiveAllUsedAnchorUnits ++
  archiveAllUsedDegreeBlock ++ archiveAllUsedDegreeOrder codes ++ archiveRepeatedSaturation ++
  ((List.ofFn fun g : Coord => g).flatMap archiveDegreeExcessCountBlock) ++
  pins ++ archiveMinTwoCandidateRectangleBlock ++ archivedOverlapBlock case ++ familyLex starts

theorem familyLexPairs_range {starts : Coord → ℕ} {g : Coord} {a b : Fin 6}
    (h : (a, b) ∈ familyLexPairs starts g) : starts g ≤ a.val ∧ a < b := by
  obtain ⟨⟨k, hk⟩, _, eq⟩ := List.mem_map.mp h
  have fromFirst := congrArg (fun p : Fin 6 × Fin 6 => p.1.val) eq
  have fromSecond := congrArg (fun p : Fin 6 × Fin 6 => p.2.val) eq
  change starts g + k = a.val at fromFirst
  change starts g + k + 1 = b.val at fromSecond
  change _ ∧ a.val < b.val
  omega

/-- The common numbered valuation of an actual size-17 design. -/
theorem common_model {G : Design 6} (lin : Linear G) (sat : Saturated G) (size : G.card = 17)
    (min : ∀ x : Label 6, 2 ≤ freq G x) :
    ∃ v : ℕ → Bool, (∀ x : Var 6, v (varNumber x) = (encode G).eval x) ∧
      (∀ (g : Coord) (a : Fin 6) (d : Fin 7),
        v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) ∧
      (∀ c ∈ archivedSupportPrefix, NumberedHolds v c) ∧
      (∀ c ∈ archiveProjectionCountBlock, NumberedHolds v c) ∧
      (∀ g : Coord, ∀ c ∈ archiveDegreeExcessCountBlock g, NumberedHolds v c) := by
  let base := designNumeric G
  have wr (w : Word 6) : base (wordNumber w) = (encode G).select w := designNumeric_core G (.word w)
  have pr (p : PairKey 6) : base (pairNumber p) = (encode G).pair p := designNumeric_core G (.pair p)
  obtain ⟨v, keep, supp, count, excess⟩ := geometry_satisfies_archived_prefix_and_cardinality
    G lin sat size (fun g a => min (g, a)) base wr pr (designNumeric_degree G)
  refine ⟨v, fun x => (keep _ (Or.inl (varNumber_le_1512 x))).trans (designNumeric_core G x),
    fun g a d => (keep _ (.inr (degreeThresholdNumber_bounds g a d))).trans
      (designNumeric_degree G g a d), supp, count, excess⟩

theorem unit_holds {v : ℕ → Bool} {id : ℕ} {b : Bool} (hi : 0 < id) (hv : v id = b) :
    NumberedHolds v [literal id b] :=
  holds_literal_of_mem (List.mem_singleton_self _) hi hv

theorem pair_false {G : Design 6} {p : PairKey 6} (h : ¬ Used G (p.i, p.a) (p.j, p.b)) :
    (encode G).pair p = false :=
  Bool.eq_false_iff.mpr (fun e => h ((pair_encode G p).1 e))

/-- A lexicographic clause holds once the two labels are in frequency order
and, at equal frequency, in incidence order. -/
theorem lexClause_holds {G : Design 6} (lin : Linear G) (v : ℕ → Bool)
    (core : ∀ x : Var 6, v (varNumber x) = (encode G).eval x)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a)))
    (g : Coord) (a b k : Fin 6) (bits : ℕ) (d : Fin 7)
    (mono : freq G (g, a) ≤ freq G (g, b))
    (tie : freq G (g, a) = freq G (g, b) → firstDifferenceOrder (geometricIncidence G g) a b) :
    NumberedHolds v (archiveMinTwoLexClause g a b k bits d) := by
  by_cases h1 : d.val ≤ freq G (g, a)
  · by_cases h2 : d.val < 6 ∧ d.val + 1 ≤ freq G (g, b)
    · have hm : literal (degreeThresholdNumber g b ⟨d.val + 1, by omega⟩) true ∈
          archiveMinTwoLexClause g a b k bits d := by
        unfold archiveMinTwoLexClause
        rw [dite_eq_left h2.1]
        simp
      exact holds_literal_of_mem hm
        (by have := (degreeThresholdNumber_bounds g b ⟨d.val + 1, by omega⟩).1; omega)
        ((deg g b _).trans (decide_eq_true h2.2))
    · have hb : freq G (g, b) ≤ d.val := by
        have six := geometry_freq_at_most_six G lin g b
        have := d.isLt
        by_cases hd : d.val < 6
        · have : ¬ d.val + 1 ≤ freq G (g, b) := fun h => h2 ⟨hd, h⟩
          omega
        · omega
      have eq : freq G (g, a) = freq G (g, b) := by omega
      apply archiveMinTwoLexClause_holds v g a b k bits d
      have e (x y : Fin 6) : v (degreePairNumber g x y) = geometricIncidence G g x y :=
        core (.pair (degreeNeighborPair g x y))
      unfold ArchivedIncidenceLE
      simp_rw [e]
      exact tie eq
  · exact holds_literal_of_mem (id := degreeThresholdNumber g a d) (b := false)
      (by simp [archiveMinTwoLexClause])
      (by have := (degreeThresholdNumber_bounds g a d).1; omega)
      ((deg g a d).trans (decide_eq_false h1))

/-- Every clause of a family formula holds in the valuation of an actual design
satisfying the block hypotheses. -/
theorem familyCNF_holds {G : Design 6} (lin : Linear G) (sat : Saturated G) (size : G.card = 17)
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
      freq G (g, a) ≤ freq G (g, b))
    (pinsOK : ∀ c ∈ pins, NumberedHolds v c)
    (inv : OverlapInvariant G case)
    (lexOK : ∀ (g : Coord) (a b : Fin 6), (a, b) ∈ familyLexPairs starts g →
      freq G (g, a) ≤ freq G (g, b) ∧
        (freq G (g, a) = freq G (g, b) → firstDifferenceOrder (geometricIncidence G g) a b)) :
    ∀ c ∈ familyCNF codes pins case starts, NumberedHolds v c := by
  have hP (p : PairKey 6) : v (pairNumber p) = (encode G).pair p := core (.pair p)
  have hW (w : Word 6) : v (wordNumber w) = (encode G).select w := core (.word w)
  intro c hc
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
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hd
    have mono := order g a b hab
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

/-! ## Block membership, used by the generated core-row witnesses -/

namespace Blocks

variable {codes : List ℕ} {pins : List (List ℤ)} {case : OverlapCase} {starts : Coord → ℕ}

private theorem inSupportPrefix {c : List ℤ} (h : c ∈ archivedSupportPrefix) :
    c ∈ familyCNF codes pins case starts := by
  simp only [familyCNF, List.mem_append, h, true_or]

theorem support {c : List ℤ} (p j : ℕ)
    (e : (archiveSupportBlock (ArchiveCoreBlocks.pairAt p))[j]? = some c) :
    c ∈ familyCNF codes pins case starts := by
  apply inSupportPrefix
  refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨ArchiveCoreBlocks.pairAt p, ?_,
    List.mem_of_getElem? e⟩))
  let ij := (archivedCoordPairs[p/36]?).getD ⟨(0,1),by decide⟩
  let a : Fin 6 := ⟨p/6%6,by omega⟩
  let b : Fin 6 := ⟨p%6,by omega⟩
  apply List.mem_flatMap.mpr
  refine ⟨ij,archivedCoordPairs_complete ij,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_ofFn.mpr ⟨a,rfl⟩,?_⟩
  exact List.mem_map.mpr ⟨b,List.mem_ofFn.mpr ⟨b,rfl⟩,rfl⟩

theorem saturation {c : List ℤ} (i : ℕ) (hi : i < 1296)
    (e : archivedCandidateNumbered (wordAtOrdinal i) = c) :
    c ∈ familyCNF codes pins case starts := by
  apply inSupportPrefix
  exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,e⟩))

theorem anchors {c : List ℤ} (j : ℕ) (e : archiveAllUsedAnchorUnits[j]? = some c) :
    c ∈ familyCNF codes pins case starts := by
  have h := List.mem_of_getElem? e
  simp only [familyCNF, List.mem_append, h, true_or, or_true]

theorem pins_mem {c : List ℤ} (j : ℕ) (e : pins[j]? = some c) :
    c ∈ familyCNF codes pins case starts := by
  have h := List.mem_of_getElem? e
  simp only [familyCNF, List.mem_append, h, true_or, or_true]

theorem degreeOrder {c : List ℤ} (j : ℕ) (e : (archiveAllUsedDegreeOrder codes)[j]? = some c) :
    c ∈ familyCNF codes pins case starts := by
  have h := List.mem_of_getElem? e
  simp only [familyCNF, List.mem_append, h, true_or, or_true]

theorem degreeRow {c : List ℤ} (g : Coord) (a : Fin 6) (p j : ℕ) (hp : p < 64)
    (e : (LatinGap.PairEncoding.degreeRow 2 g a (degreePattern p))[j]? = some c) :
    c ∈ familyCNF codes pins case starts := by
  have hrow : c ∈ degreeBlock 2 g a := List.mem_append.mpr (.inl
    (List.mem_flatMap.mpr ⟨p,List.mem_range.mpr hp,List.mem_of_getElem? e⟩))
  have hd : c ∈ archiveAllUsedDegreeBlock := List.mem_flatMap.mpr
    ⟨g,List.mem_ofFn.mpr ⟨g,rfl⟩, List.mem_flatMap.mpr ⟨a,List.mem_ofFn.mpr ⟨a,rfl⟩,hrow⟩⟩
  simp only [familyCNF, List.mem_append, hd, true_or, or_true]

theorem degreeUnit {c : List ℤ} (g : Coord) (a : Fin 6) (j : ℕ)
    (e : ((((List.ofFn (fun d : Fin 7 => d)).filter fun d => decide (d.val < 2)).map fun d =>
      [literal (degreeThresholdNumber g a d) true]))[j]? = some c) :
    c ∈ familyCNF codes pins case starts := by
  have hrow : c ∈ degreeBlock 2 g a := List.mem_append.mpr (.inr (List.mem_of_getElem? e))
  have hd : c ∈ archiveAllUsedDegreeBlock := List.mem_flatMap.mpr
    ⟨g,List.mem_ofFn.mpr ⟨g,rfl⟩, List.mem_flatMap.mpr ⟨a,List.mem_ofFn.mpr ⟨a,rfl⟩,hrow⟩⟩
  simp only [familyCNF, List.mem_append, hd, true_or, or_true]

theorem excessHi {c : List ℤ} (g : Coord) (r j : ℕ) (hr : r < 19)
    (e : (ArchiveCoreBlocks.counterRow 19 5 (9982+190*g.val) (degreeExcessCounterId g) true r)[j]?
      = some c) :
    c ∈ familyCNF codes pins case starts := by
  have hcnt : c ∈ numericSequentialBlock 19 5 (9982+190*g.val) (degreeExcessCounterId g) true :=
    List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,List.mem_of_getElem? e⟩
  have he : c ∈ ((List.ofFn fun g : Coord => g).flatMap archiveDegreeExcessCountBlock) :=
    List.mem_flatMap.mpr ⟨g,List.mem_ofFn.mpr ⟨g,rfl⟩,List.mem_append.mpr (.inr hcnt)⟩
  simp only [familyCNF, List.mem_append, he, true_or, or_true]

theorem excessLo {c : List ℤ} (g : Coord) (r j : ℕ) (hr : r < 5)
    (e : (ArchiveCoreBlocks.counterRow 5 19 (9887+190*g.val) (degreeExcessCounterId g) false r)[j]?
      = some c) :
    c ∈ familyCNF codes pins case starts := by
  have hcnt : c ∈ numericSequentialBlock 5 19 (9887+190*g.val) (degreeExcessCounterId g) false :=
    List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,List.mem_of_getElem? e⟩
  have he : c ∈ ((List.ofFn fun g : Coord => g).flatMap archiveDegreeExcessCountBlock) :=
    List.mem_flatMap.mpr ⟨g,List.mem_ofFn.mpr ⟨g,rfl⟩,List.mem_append.mpr (.inl hcnt)⟩
  simp only [familyCNF, List.mem_append, he, true_or, or_true]

theorem projectionLo {c : List ℤ} (r j : ℕ) (hr : r < 17)
    (e : (ArchiveCoreBlocks.counterRow 17 19 9073 projectionCounterId false r)[j]? = some c) :
    c ∈ familyCNF codes pins case starts := by
  have hcnt : c ∈ numericSequentialBlock 17 19 9073 projectionCounterId false :=
    List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,List.mem_of_getElem? e⟩
  have hp : c ∈ archiveProjectionCountBlock := List.mem_append.mpr (.inl hcnt)
  simp only [familyCNF, List.mem_append, hp, true_or, or_true]

theorem projectionHi {c : List ℤ} (r j : ℕ) (hr : r < 19)
    (e : (ArchiveCoreBlocks.counterRow 19 17 9396 projectionCounterId true r)[j]? = some c) :
    c ∈ familyCNF codes pins case starts := by
  have hcnt : c ∈ numericSequentialBlock 19 17 9396 projectionCounterId true :=
    List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,List.mem_of_getElem? e⟩
  have hp : c ∈ archiveProjectionCountBlock := List.mem_append.mpr (.inr hcnt)
  simp only [familyCNF, List.mem_append, hp, true_or, or_true]

theorem rectangle {c : List ℤ} (i j : Coord) (h : i < j) (si : ℕ) (a b z t : Fin 6)
    (e : ((opposites i j)[si]?).map
      (fun s => minTwoCandidateRectangleClause ⟨i, j, h, a, b⟩ s z t) = some c) :
    c ∈ familyCNF codes pins case starts := by
  cases hs : (opposites i j)[si]? with
  | none => simp [hs] at e
  | some s =>
    simp only [hs, Option.map_some, Option.some.injEq] at e
    have hr : c ∈ archiveMinTwoCandidateRectangleBlock := by
      refine List.mem_flatMap.mpr ⟨⟨(i, j), h⟩, archivedCoordPairs_complete _, ?_⟩
      refine List.mem_flatMap.mpr ⟨s, List.mem_of_getElem? hs, ?_⟩
      refine List.mem_flatMap.mpr ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, ?_⟩
      refine List.mem_flatMap.mpr ⟨b, List.mem_ofFn.mpr ⟨b, rfl⟩, ?_⟩
      refine List.mem_flatMap.mpr ⟨z, List.mem_ofFn.mpr ⟨z, rfl⟩, ?_⟩
      exact List.mem_map.mpr ⟨t, List.mem_ofFn.mpr ⟨t, rfl⟩, e⟩
    simp only [familyCNF, List.mem_append, hr, true_or, or_true]

theorem overlap {c : List ℤ} (i j : Coord) (h : i < j) (si xi : ℕ) (a b : Fin 6)
    (e : ((opposites i j)[si]?).bind
      (fun s => ((overlapTuples case ⟨i, j, h, a, b⟩ s)[xi]?).map
        (overlapClause ⟨i, j, h, a, b⟩)) = some c) :
    c ∈ familyCNF codes pins case starts := by
  cases hs : (opposites i j)[si]? with
  | none => simp [hs] at e
  | some s =>
    simp only [hs, Option.bind_some] at e
    cases hx : (overlapTuples case ⟨i, j, h, a, b⟩ s)[xi]? with
    | none => simp [hx] at e
    | some xs =>
      simp only [hx, Option.map_some, Option.some.injEq] at e
      have hr : c ∈ archivedOverlapBlock case := by
        refine List.mem_flatMap.mpr ⟨⟨(i, j), h⟩, archivedCoordPairs_complete _, ?_⟩
        refine List.mem_flatMap.mpr ⟨s, List.mem_of_getElem? hs, ?_⟩
        refine List.mem_flatMap.mpr ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, ?_⟩
        refine List.mem_flatMap.mpr ⟨b, List.mem_ofFn.mpr ⟨b, rfl⟩, ?_⟩
        exact List.mem_map.mpr ⟨xs, List.mem_of_getElem? hx, e⟩
      simp only [familyCNF, List.mem_append, hr, true_or, or_true]

theorem lex {c : List ℤ} (g : Coord) (a b k : Fin 6) (bits : ℕ) (d : Fin 7)
    (ab : (a, b) ∈ familyLexPairs starts g) (hb : bits < 2 ^ k.val)
    (hd : 2 ≤ d.val) (e : archiveMinTwoLexClause g a b k bits d = c) :
    c ∈ familyCNF codes pins case starts := by
  have hl : c ∈ familyLex starts := by
    apply List.mem_flatMap.mpr
    refine ⟨g, List.mem_ofFn.mpr ⟨g, rfl⟩, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨(a, b), ab, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨k, List.mem_ofFn.mpr ⟨k, rfl⟩, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨bits, List.mem_range.mpr hb, ?_⟩
    apply List.mem_map.mpr
    refine ⟨d, ?_, e⟩
    exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨d, rfl⟩, decide_eq_true hd⟩
  simp only [familyCNF, List.mem_append, hl, or_true]

end Blocks

#print axioms common_model
#print axioms lexClause_holds
#print axioms familyCNF_holds
#print axioms Blocks.support
#print axioms Blocks.rectangle
#print axioms Blocks.overlap
#print axioms Blocks.lex

end LatinGap.PairEncoding.Families
