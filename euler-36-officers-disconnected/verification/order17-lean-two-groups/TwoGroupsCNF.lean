import OneGeometry

/-!
# The nine corrected two-groups formulas and their clause-level validity

Case 3 of the size-17, degree-two split ("two groups"): an unused pair of
degree-two labels `x, y` has one common used neighbour in each of the two other
groups.  After the normalization in `TwoGroupsGeometry` the two words through
`x` are `0000, 0111`, `y = (1, 2)`, and the two words through `y` are one of the
three overlap diagrams (`Diag`).

* `lowCNF δ ax` is `min2_f17.py δ` followed by the low-profile rows of
  `double_low.py` (`ax = .zero`: no four high labels in group 0; `ax = .two`:
  labels `0, 1, 2` of group 2 have frequency two), **without** the four
  anchor-order rows `freq(1,0) ≤ freq(1,1)` (see
  `order17-exact/anchor-order-check`).  It is the corrected DIMACS file row for
  row.
* `highCNF δ` is `double.py 17 2 cnf-only 4:4 δ` without the same four rows.  It
  is written as the family body `familyCNF δ.codes (twoWordPins δ) .double` plus
  the rows that `double.py` adds: one row `¬w ∨ ⋁_g freq(g, w g) ≥ 2` per word and,
  per group, a PySAT sequential counter "at least four labels of frequency at
  least three" (auxiliaries `10647 + 8g + slot`).  This is the same clause multiset
  as the corrected DIMACS file, in a different order (checked by `stage-two.py`).

`lowCNF_holds` and `highCNF_holds` prove that the numbered valuation of a
normalized design satisfies every row, given the profile facts.  No anchor-order
row is used: they are removed from both lists.
-/

set_option maxHeartbeats 800000

namespace LatinGap.PairEncoding.Families
open LatinGap LatinGap.PairEncoding

/-! ## Diagrams and clause lists -/

/-- The three overlap diagrams, named by the two words through `y = (1, 2)`:
`same` = `1202, 2220`; `cross1` = `1201, 2222`; `cross2` = `1202, 2221`. -/
inductive Diag where
  | same | cross1 | cross2
  deriving DecidableEq, Repr

namespace Diag

def y1 : Diag → ℕ
  | same => 1202 | cross1 => 1201 | cross2 => 1202

def y2 : Diag → ℕ
  | same => 2220 | cross1 => 2222 | cross2 => 2221

def codes (δ : Diag) : List ℕ := [δ.y1, δ.y2]

def starts (δ : Diag) : Coord → ℕ := archivePinnedPrefix δ.codes

theorem starts_eq (δ : Diag) : ∀ g : Coord, δ.starts g = 3 := by
  cases δ <;> decide

end Diag

/-- The four case units shared by both profiles (in generator order). -/
def twoWordPins (δ : Diag) : List (List ℤ) :=
  [[literal (degreeThresholdNumber 1 2 3) false],
   [literal (pairNumber ⟨0, 1, by decide, 0, 2⟩) false],
   [literal (wordNumber (decimalWord δ.y1)) true],
   [literal (wordNumber (decimalWord δ.y2)) true]]

def topLabels : List (Fin 6) := [3, 4, 5]

/-- The case block of `min2_f17.py double-*`: the four units, the forced
`3 × 3` rectangle between groups 2 and 3, and its frequency consequences. -/
def lowPins (δ : Diag) : List (List ℤ) :=
  twoWordPins δ ++
  (topLabels.flatMap fun c => topLabels.map fun d =>
    [literal (pairNumber ⟨2, 3, by decide, c, d⟩) true]) ++
  (topLabels.map fun c => [literal (degreeThresholdNumber 2 c 3) true]) ++
  (topLabels.map fun d => [literal (degreeThresholdNumber 3 d 3) true])

/-- Which group carries at least three degree-two labels in a low profile. -/
inductive LowAxis where
  | zero | two
  deriving DecidableEq, Repr

/-- `itertools.combinations(range(6), 4)`. -/
def fourSets : List (List (Fin 6)) :=
  [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,1,3,4],[0,1,3,5],[0,1,4,5],[0,2,3,4],[0,2,3,5],
   [0,2,4,5],[0,3,4,5],[1,2,3,4],[1,2,3,5],[1,2,4,5],[1,3,4,5],[2,3,4,5]]

/-- The rows appended by `double_low.py`. -/
def LowAxis.rows : LowAxis → List (List ℤ)
  | .zero => fourSets.map fun S => S.map fun a => literal (degreeThresholdNumber 0 a 3) false
  | .two => ([0, 1, 2] : List (Fin 6)).map fun a => [literal (degreeThresholdNumber 2 a 3) false]

def notAnchorRow (c : List ℤ) : Bool := !(anchorOrderRows.contains c)

def lowCNF (δ : Diag) (ax : LowAxis) : List (List ℤ) :=
  (familyCNF δ.codes (lowPins δ) .double δ.starts ++ ax.rows).filter notAnchorRow

/-- `¬ w ∨ freq(0, w 0) ≥ 2 ∨ … ∨ freq(3, w 3) ≥ 2` (`double.py`, one per word). -/
def highWordRow (w : Word 6) : List ℤ :=
  literal (wordNumber w) false ::
    List.ofFn fun g : Coord => literal (degreeThresholdNumber g (w g) 2) true

def highIdx (g : Coord) (i : ℕ) : ℕ := degreeThresholdNumber g ⟨i % 6, by omega⟩ 3

def highCountBase (g : Coord) : ℕ := 10647 + 8 * g.val

/-- `CardEnc.atleast([freq(g,a) ≥ 3 for a], 4)` as emitted by PySAT 1.8.dev24. -/
def highCountBlock (g : Coord) : List (List ℤ) :=
  numericSequentialBlock 4 2 (highCountBase g) (highIdx g) false

def highExtra : List (List ℤ) :=
  ((List.range 1296).map fun i => highWordRow (wordAtOrdinal i)) ++
    (List.ofFn fun g : Coord => g).flatMap highCountBlock

def highCNF (δ : Diag) : List (List ℤ) :=
  (familyCNF δ.codes (twoWordPins δ) .double δ.starts ++ highExtra).filter notAnchorRow

/-! ## Membership, used by the generated core-row witnesses -/

theorem mem_lowCNF {δ : Diag} {ax : LowAxis} {c : List ℤ}
    (h : c ∈ familyCNF δ.codes (lowPins δ) .double δ.starts ∨ c ∈ ax.rows)
    (fresh : anchorOrderRows.contains c = false) : c ∈ lowCNF δ ax :=
  List.mem_filter.mpr ⟨List.mem_append.mpr h, by simp only [notAnchorRow, fresh, Bool.not_false]⟩

theorem mem_highCNF {δ : Diag} {c : List ℤ}
    (h : c ∈ familyCNF δ.codes (twoWordPins δ) .double δ.starts ∨ c ∈ highExtra)
    (fresh : anchorOrderRows.contains c = false) : c ∈ highCNF δ :=
  List.mem_filter.mpr ⟨List.mem_append.mpr h, by simp only [notAnchorRow, fresh, Bool.not_false]⟩

theorem axisMem {ax : LowAxis} {c : List ℤ} (j : ℕ) (e : ax.rows[j]? = some c) : c ∈ ax.rows :=
  List.mem_of_getElem? e

theorem highWordMem {c : List ℤ} (i : ℕ) (hi : i < 1296) (e : highWordRow (wordAtOrdinal i) = c) :
    c ∈ highExtra :=
  List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e⟩))

theorem highCountMem {c : List ℤ} (g : Coord) (r j : ℕ) (hr : r < 4)
    (e : (ArchiveCoreBlocks.counterRow 4 2 (highCountBase g) (highIdx g) false r)[j]? = some c) :
    c ∈ highExtra := by
  have hb : c ∈ highCountBlock g :=
    List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_of_getElem? e⟩
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨g, List.mem_ofFn.mpr ⟨g, rfl⟩, hb⟩))

/-! ## Validity of the family body without the anchor rows -/

/-- The common hypotheses on a normalized design, in the form used by both
profiles. -/
theorem twoBody_holds {G : Design 6} (lin : Linear G) (sat : Saturated G) (size : G.card = 17)
    (min : ∀ x : Label 6, 2 ≤ freq G x) (δ : Diag) (pins : List (List ℤ)) (v : ℕ → Bool)
    (core : ∀ x : Var 6, v (varNumber x) = (encode G).eval x)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a)))
    (supp : ∀ c ∈ archivedSupportPrefix, NumberedHolds v c)
    (count : ∀ c ∈ archiveProjectionCountBlock, NumberedHolds v c)
    (excess : ∀ g : Coord, ∀ c ∈ archiveDegreeExcessCountBlock g, NumberedHolds v c)
    (anchor0 : decimalWord 0 ∈ G) (anchor1 : decimalWord 111 ∈ G) (x2 : freq G (0, 0) = 2)
    (pinsOK : ∀ c ∈ pins, NumberedHolds v c) (inv : NoTwoOnOneSide G)
    (sorted : ∀ (g : Coord) (a b : Fin 6), 3 ≤ a.val → a < b → freq G (g, a) ≤ freq G (g, b))
    (lexed : ∀ (g : Coord) (a b : Fin 6), 3 ≤ a.val → a < b → freq G (g, a) = freq G (g, b) →
      firstDifferenceOrder (geometricIncidence G g) a b) :
    ∀ c ∈ familyCNF δ.codes pins .double δ.starts, c ∉ anchorOrderRows → NumberedHolds v c := by
  have st := Diag.starts_eq δ
  have order : ∀ (g : Coord) (a b : Fin 6), (a, b) ∈ archiveMinTwoDegreeOrderPairs δ.codes g →
      ¬ (g = 1 ∧ a = 0 ∧ b = 1) → freq G (g, a) ≤ freq G (g, b) := by
    intro g a b hab skip
    rcases degreeOrderPairs_cases hab with ⟨h, lt⟩ | ⟨rfl, rfl, rfl⟩
    · have e : archivePinnedPrefix δ.codes g = 3 := st g
      exact sorted g a b (by rw [e] at h; exact h) lt
    · exact absurd ⟨rfl, rfl, rfl⟩ skip
  have lexOK : ∀ (g : Coord) (a b : Fin 6), (a, b) ∈ familyLexPairs δ.starts g →
      freq G (g, a) ≤ freq G (g, b) ∧
        (freq G (g, a) = freq G (g, b) → firstDifferenceOrder (geometricIncidence G g) a b) := by
    intro g a b hab
    obtain ⟨h, lt⟩ := familyLexPairs_range hab
    rw [st g] at h
    exact ⟨sorted g a b h lt, lexed g a b h lt⟩
  exact familyCNF_holds_skipAnchor lin sat size min δ.codes pins .double δ.starts v core deg supp
    count excess anchor0 anchor1 x2 order pinsOK inv lexOK

/-! ## The extra high-profile rows -/

theorem highWordRow_holds {G : Design 6} (min : ∀ x : Label 6, 2 ≤ freq G x) (v : ℕ → Bool)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) (w : Word 6) :
    NumberedHolds v (highWordRow w) :=
  holds_literal_of_mem (id := degreeThresholdNumber 0 (w 0) 2) (b := true)
    (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨0, rfl⟩))
    (by have := (degreeThresholdNumber_bounds 0 (w 0) 2).1; omega)
    ((deg 0 (w 0) 2).trans (decide_eq_true (min (0, w 0))))

/-- Overwrite the 32 high-profile counter states (numbers `10647 … 10678`). -/
def installHigh (s : ℕ → ℕ → ℕ → Bool) (v : ℕ → Bool) (i : ℕ) : Bool :=
  if 10647 ≤ i ∧ i < 10679 then stateAtSequentialSlot 2 (s ((i - 10647) / 8)) ((i - 10647) % 8)
  else v i

theorem installHigh_below (s : ℕ → ℕ → ℕ → Bool) (v : ℕ → Bool) {i : ℕ} (h : i < 10647) :
    installHigh s v i = v i := by
  have t : ¬ (10647 ≤ i ∧ i < 10679) := by omega
  simp only [installHigh, t, ite_false]

theorem installHigh_reads (s : ℕ → ℕ → ℕ → Bool) (v : ℕ → Bool) (g : Coord) (r j : ℕ)
    (hr : r < 4) (hj : j < 2) :
    installHigh s v (highCountBase g + sequentialSlot 2 r j) = s g.val r j := by
  have slot := sequentialSlot_inRange 4 2 r j (by decide) hr hj
  have hg := g.isLt
  have t : 10647 ≤ highCountBase g + sequentialSlot 2 r j ∧
      highCountBase g + sequentialSlot 2 r j < 10679 := by
    unfold highCountBase; omega
  have e1 : (highCountBase g + sequentialSlot 2 r j - 10647) / 8 = g.val := by
    unfold highCountBase; omega
  have e2 : (highCountBase g + sequentialSlot 2 r j - 10647) % 8 = sequentialSlot 2 r j := by
    unfold highCountBase; omega
  simp only [installHigh, t, and_self, ite_true, e1, e2]
  exact stateAtSequentialSlot_correct 2 r j hj (s g.val)

/-! ## Variable bounds of the counter blocks, for transport to `installHigh` -/

theorem holds_transfer {v w : ℕ → Bool} {c : List ℤ}
    (agree : ∀ l ∈ c, w l.natAbs = v l.natAbs) (h : NumberedHolds v c) : NumberedHolds w c := by
  obtain ⟨l, hl, h0, he⟩ := h
  exact ⟨l, hl, h0, (agree l hl).trans he⟩

theorem natAbs_literal {id : ℕ} (h : 0 < id) (b : Bool) : (literal id b).natAbs = id :=
  (literal_spec h b).2.1

theorem supportPrefix_below : ∀ c ∈ archivedSupportPrefix, ∀ l ∈ c, l.natAbs < 10647 := by
  have pb (p : PairKey 6) (b : Bool) : (literal (pairNumber p) b).natAbs < 10647 := by
    have := pairNumber_bounds p
    rw [natAbs_literal (by omega)]; omega
  have wb (p : PairKey 6) (i : ℕ) (b : Bool) :
      (literal (supportWordInputId p i) b).natAbs < 10647 := by
    have := wordNumber_bounds (supportWord p ⟨i % 36, by omega⟩)
    unfold supportWordInputId
    rw [natAbs_literal (by omega)]; omega
  intro c hc l hl
  rcases List.mem_append.mp hc with h | h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨ij, _, rfl⟩ := List.mem_map.mp hl
    exact pb _ true
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp hp with rfl | hp
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact pb p false
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
        exact wb p i true
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
        simp only [supportForwardNumberedClause, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact wb p i false
        · exact pb p true
      · have hb := supportCounterBase_bounds p
        refine numericSequentialBlock_variables 35 1 (supportCounterBase p) (supportWordInputId p)
          true (by decide) (by omega) ?_ (fun n => n < 10647) ?_ ?_ c hp l hl
        · intro i _
          have := wordNumber_bounds (supportWord p ⟨i % 36, by omega⟩)
          unfold supportWordInputId; omega
        · intro i _
          have := wordNumber_bounds (supportWord p ⟨i % 36, by omega⟩)
          change supportWordInputId p i < 10647
          unfold supportWordInputId; omega
        · intro r hr j hj
          have := sequentialSlot_inRange 35 1 r j (by decide) hr hj
          change supportCounterBase p + sequentialSlot 1 r j < 10647
          omega

theorem projection_below : ∀ c ∈ archiveProjectionCountBlock, ∀ l ∈ c, l.natAbs < 10647 := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · refine numericSequentialBlock_variables 17 19 9073 projectionCounterId false (by decide)
      (by decide) (fun i _ => by unfold projectionCounterId; omega) (fun n => n < 10647)
      (fun i hi => by unfold projectionCounterId; omega)
      ?_ c h
    intro r hr j hj
    have := sequentialSlot_inRange 17 19 r j (by decide) hr hj
    change 9073 + sequentialSlot 19 r j < 10647
    omega
  · refine numericSequentialBlock_variables 19 17 9396 projectionCounterId true (by decide)
      (by decide) (fun i _ => by unfold projectionCounterId; omega) (fun n => n < 10647)
      (fun i hi => by unfold projectionCounterId; omega)
      ?_ c h
    intro r hr j hj
    have := sequentialSlot_inRange 19 17 r j (by decide) hr hj
    change 9396 + sequentialSlot 17 r j < 10647
    omega

theorem excess_below (g : Coord) :
    ∀ c ∈ archiveDegreeExcessCountBlock g, ∀ l ∈ c, l.natAbs < 10647 := by
  have hg := g.isLt
  have ib (i : ℕ) : 9719 ≤ degreeExcessCounterId g i ∧ degreeExcessCounterId g i ≤ 9886 :=
    degreeThresholdNumber_bounds _ _ _
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · refine numericSequentialBlock_variables 5 19 (9887 + 190 * g.val) (degreeExcessCounterId g)
      false (by decide) (by omega) (fun i _ => by have := ib i; omega) (fun n => n < 10647)
      (fun i _ => by have := ib i; change degreeExcessCounterId g i < 10647; omega) ?_ c h
    intro r hr j hj
    have := sequentialSlot_inRange 5 19 r j (by decide) hr hj
    change 9887 + 190 * g.val + sequentialSlot 19 r j < 10647
    omega
  · refine numericSequentialBlock_variables 19 5 (9982 + 190 * g.val) (degreeExcessCounterId g)
      true (by decide) (by omega) (fun i _ => by have := ib i; omega) (fun n => n < 10647)
      (fun i _ => by have := ib i; change degreeExcessCounterId g i < 10647; omega) ?_ c h
    intro r hr j hj
    have := sequentialSlot_inRange 19 5 r j (by decide) hr hj
    change 9982 + 190 * g.val + sequentialSlot 5 r j < 10647
    omega

/-! ## At most two degree-two labels per group gives the counter states -/

theorem prefixOnes_congr {x y : ℕ → Bool} : ∀ n : ℕ, (∀ i < n, x i = y i) →
    prefixOnes x n = prefixOnes y n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [prefixOnes]
    rw [prefixOnes_congr n (fun i hi => h i (by omega)), h n (by omega)]

/-- Six Boolean labels with no three selected have at most two selected. -/
theorem prefixOnes_six_of_no_three : ∀ f : Fin 6 → Bool,
    (∀ a b c : Fin 6, a < b → b < c → (f a && f b && f c) = false) →
    prefixOnes (fun i => f ⟨i % 6, by omega⟩) 6 ≤ 2 := by
  decide +kernel

/-- No three labels of frequency two in a group. -/
def NoThreeLow (G : Design 6) (g : Coord) : Prop :=
  ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
    3 ≤ freq G (g, a) ∨ 3 ≤ freq G (g, b) ∨ 3 ≤ freq G (g, c)

theorem lows_le_two {G : Design 6} {g : Coord} (h : NoThreeLow G g) :
    prefixOnes (fun i => !decide (3 ≤ freq G (g, ⟨i % 6, by omega⟩))) 6 ≤ 2 := by
  apply prefixOnes_six_of_no_three (fun a => !decide (3 ≤ freq G (g, a)))
  intro a b c ab bc
  rcases h a b c (ne_of_lt ab) (ne_of_lt (ab.trans bc)) (ne_of_lt bc) with h | h | h <;>
    simp [h]

/-- The common numbered valuation, with the high-profile counter states
installed.  Needs at most two degree-two labels in every group. -/
theorem high_common_model {G : Design 6} (lin : Linear G) (sat : Saturated G)
    (size : G.card = 17) (min : ∀ x : Label 6, 2 ≤ freq G x) (prof : ∀ g, NoThreeLow G g) :
    ∃ v : ℕ → Bool, (∀ x : Var 6, v (varNumber x) = (encode G).eval x) ∧
      (∀ (g : Coord) (a : Fin 6) (d : Fin 7),
        v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) ∧
      (∀ c ∈ archivedSupportPrefix, NumberedHolds v c) ∧
      (∀ c ∈ archiveProjectionCountBlock, NumberedHolds v c) ∧
      (∀ g : Coord, ∀ c ∈ archiveDegreeExcessCountBlock g, NumberedHolds v c) ∧
      (∀ g : Coord, ∀ c ∈ highCountBlock g, NumberedHolds v c) := by
  obtain ⟨v, core, deg, supp, count, excess⟩ := common_model lin sat size min
  let x (g : Coord) : ℕ → Bool := fun i => !decide (3 ≤ freq G (g, ⟨i % 6, by omega⟩))
  have ex (g : Coord) : ∃ s, SequentialBound 4 2 (x g) s :=
    (sequentialBound_iff 4 2 (by decide) (x g)).mpr (lows_le_two (prof g))
  choose s hs using ex
  let t : ℕ → ℕ → ℕ → Bool := fun n => if h : n < 4 then s ⟨n, h⟩ else fun _ _ => false
  have ht (g : Coord) : t g.val = s g := by
    simp [t, g.isLt]
  let w := installHigh t v
  have below {i : ℕ} (h : i < 10647) : w i = v i := installHigh_below t v h
  have agree (c : List ℤ) (hb : ∀ l ∈ c, l.natAbs < 10647) : ∀ l ∈ c, w l.natAbs = v l.natAbs :=
    fun l hl => below (hb l hl)
  refine ⟨w, fun y => ?_, fun g a d => ?_, fun c hc => ?_, fun c hc => ?_, fun g c hc => ?_,
    fun g c hc => ?_⟩
  · exact (below (by have := varNumber_le_1512 y; omega)).trans (core y)
  · exact (below (by have := (degreeThresholdNumber_bounds g a d).2; omega)).trans (deg g a d)
  · exact holds_transfer (agree c (supportPrefix_below c hc)) (supp c hc)
  · exact holds_transfer (agree c (projection_below c hc)) (count c hc)
  · exact holds_transfer (agree c (excess_below g c hc)) (excess g c hc)
  · have hg := g.isLt
    have ib (i : ℕ) : 9719 ≤ highIdx g i ∧ highIdx g i ≤ 9886 := degreeThresholdNumber_bounds _ _ _
    refine numericSequentialBlock_holds 4 2 (highCountBase g) (highIdx g) false w
      (by unfold highCountBase; omega) (fun i _ => by have := ib i; omega) ?_ c hc
    refine sequentialBound_of_local_agreement 4 2 (by decide) (x g) _ (s g) _ ?_ ?_ (hs g)
    · intro i _
      have e : w (highIdx g i) = decide (3 ≤ freq G (g, ⟨i % 6, by omega⟩)) :=
        (below (by have := ib i; omega)).trans (deg g _ 3)
      simp only [numericCounterInput, Bool.false_eq_true, ite_false, e, x]
    · intro r hr j hj
      show s g r j = installHigh t v (highCountBase g + sequentialSlot 2 r j)
      rw [installHigh_reads t v g r j hr hj, ht g]

/-! ## The full clause lists -/

/-- No four labels of frequency at least three in a group. -/
def NoFourHigh (G : Design 6) (g : Coord) : Prop :=
  ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    freq G (g, a) < 3 ∨ freq G (g, b) < 3 ∨ freq G (g, c) < 3 ∨ freq G (g, d) < 3

theorem axisZero_holds {G : Design 6} (h : NoFourHigh G 0) (v : ℕ → Bool)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) :
    ∀ c ∈ LowAxis.zero.rows, NumberedHolds v c := by
  have low (a : Fin 6) (S : List (Fin 6)) (ha : a ∈ S) (lt : freq G (0, a) < 3) :
      NumberedHolds v (S.map fun a => literal (degreeThresholdNumber 0 a 3) false) :=
    holds_literal_of_mem (List.mem_map_of_mem ha)
      (by have := (degreeThresholdNumber_bounds 0 a 3).1; omega)
      ((deg 0 a 3).trans (decide_eq_false (by omega)))
  intro c hc
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hc
  have four : ∀ S ∈ fourSets, ∃ a b c d : Fin 6, S = [a, b, c, d] ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧
      b ≠ c ∧ b ≠ d ∧ c ≠ d := by decide
  obtain ⟨a, b, c', d, rfl, h1, h2, h3, h4, h5, h6⟩ := four S hS
  rcases h a b c' d h1 h2 h3 h4 h5 h6 with lt | lt | lt | lt
  · exact low a _ (by simp) lt
  · exact low b _ (by simp) lt
  · exact low c' _ (by simp) lt
  · exact low d _ (by simp) lt

theorem axisTwo_holds {G : Design 6} (lows : ∀ a : Fin 6, a.val < 3 → freq G (2, a) < 3)
    (v : ℕ → Bool)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) :
    ∀ c ∈ LowAxis.two.rows, NumberedHolds v c := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  have h3 : a.val < 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> decide
  exact holds_literal_of_mem (List.mem_singleton_self _)
    (by have := (degreeThresholdNumber_bounds 2 a 3).1; omega)
    ((deg 2 a 3).trans (decide_eq_false (by have := lows a h3; omega)))

/-- Every row of `lowCNF δ ax` holds. -/
theorem lowCNF_holds {G : Design 6} (lin : Linear G) (sat : Saturated G) (size : G.card = 17)
    (min : ∀ x : Label 6, 2 ≤ freq G x) (δ : Diag) (ax : LowAxis) (v : ℕ → Bool)
    (core : ∀ x : Var 6, v (varNumber x) = (encode G).eval x)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a)))
    (supp : ∀ c ∈ archivedSupportPrefix, NumberedHolds v c)
    (count : ∀ c ∈ archiveProjectionCountBlock, NumberedHolds v c)
    (excess : ∀ g : Coord, ∀ c ∈ archiveDegreeExcessCountBlock g, NumberedHolds v c)
    (anchor0 : decimalWord 0 ∈ G) (anchor1 : decimalWord 111 ∈ G) (x2 : freq G (0, 0) = 2)
    (pinsOK : ∀ c ∈ lowPins δ, NumberedHolds v c) (inv : NoTwoOnOneSide G)
    (sorted : ∀ (g : Coord) (a b : Fin 6), 3 ≤ a.val → a < b → freq G (g, a) ≤ freq G (g, b))
    (lexed : ∀ (g : Coord) (a b : Fin 6), 3 ≤ a.val → a < b → freq G (g, a) = freq G (g, b) →
      firstDifferenceOrder (geometricIncidence G g) a b)
    (axOK : ∀ c ∈ ax.rows, NumberedHolds v c) :
    ∀ c ∈ lowCNF δ ax, NumberedHolds v c := by
  intro c hc
  obtain ⟨hm, hf⟩ := List.mem_filter.mp hc
  rcases List.mem_append.mp hm with h | h
  · refine twoBody_holds lin sat size min δ (lowPins δ) v core deg supp count excess anchor0
      anchor1 x2 pinsOK inv sorted lexed c h fun hin => ?_
    have : anchorOrderRows.contains c = true := List.contains_iff_mem.mpr hin
    simp only [notAnchorRow, this, Bool.not_true, Bool.false_eq_true] at hf
  · exact axOK c h

/-- Every row of `highCNF δ` holds. -/
theorem highCNF_holds {G : Design 6} (lin : Linear G) (sat : Saturated G) (size : G.card = 17)
    (min : ∀ x : Label 6, 2 ≤ freq G x) (δ : Diag) (v : ℕ → Bool)
    (core : ∀ x : Var 6, v (varNumber x) = (encode G).eval x)
    (deg : ∀ (g : Coord) (a : Fin 6) (d : Fin 7),
      v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a)))
    (supp : ∀ c ∈ archivedSupportPrefix, NumberedHolds v c)
    (count : ∀ c ∈ archiveProjectionCountBlock, NumberedHolds v c)
    (excess : ∀ g : Coord, ∀ c ∈ archiveDegreeExcessCountBlock g, NumberedHolds v c)
    (highs : ∀ g : Coord, ∀ c ∈ highCountBlock g, NumberedHolds v c)
    (anchor0 : decimalWord 0 ∈ G) (anchor1 : decimalWord 111 ∈ G) (x2 : freq G (0, 0) = 2)
    (pinsOK : ∀ c ∈ twoWordPins δ, NumberedHolds v c) (inv : NoTwoOnOneSide G)
    (sorted : ∀ (g : Coord) (a b : Fin 6), 3 ≤ a.val → a < b → freq G (g, a) ≤ freq G (g, b))
    (lexed : ∀ (g : Coord) (a b : Fin 6), 3 ≤ a.val → a < b → freq G (g, a) = freq G (g, b) →
      firstDifferenceOrder (geometricIncidence G g) a b) :
    ∀ c ∈ highCNF δ, NumberedHolds v c := by
  intro c hc
  obtain ⟨hm, hf⟩ := List.mem_filter.mp hc
  rcases List.mem_append.mp hm with h | h
  · refine twoBody_holds lin sat size min δ (twoWordPins δ) v core deg supp count excess anchor0
      anchor1 x2 pinsOK inv sorted lexed c h fun hin => ?_
    have : anchorOrderRows.contains c = true := List.contains_iff_mem.mpr hin
    simp only [notAnchorRow, this, Bool.not_true, Bool.false_eq_true] at hf
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact highWordRow_holds min v deg _
    · obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp h
      exact highs g c hg

#print axioms Diag.starts_eq
#print axioms twoBody_holds
#print axioms installHigh_reads
#print axioms supportPrefix_below
#print axioms prefixOnes_six_of_no_three
#print axioms high_common_model
#print axioms axisZero_holds
#print axioms lowCNF_holds
#print axioms highCNF_holds

end LatinGap.PairEncoding.Families
