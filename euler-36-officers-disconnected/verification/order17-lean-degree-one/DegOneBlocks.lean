import DegOneCNF
import FamilyTransport

/-!
# Membership of individual rows in `degOneCNF pins`

Each lemma names one row of `degOneCNF pins` by the parameters of its block
(the recipe written by `degone.py --recipes`).  The generated band modules
use these lemmas with `rfl`/`decide` side conditions only.
-/

set_option maxHeartbeats 400000

namespace LatinGap.PairEncoding.DegreeOne.Mem
open LatinGap LatinGap.PairEncoding

variable {pins : List (List ℤ)}

private theorem inPrefix {c : List ℤ} (h : c ∈ archivedSupportPrefix) : c ∈ degOneCNF pins := by
  simp only [degOneCNF, List.mem_append, h, true_or]

private theorem viaProjection {c : List ℤ} (h : c ∈ archiveProjectionCountBlock) : c ∈ degOneCNF pins := by
  simp only [degOneCNF, List.mem_append, h, true_or, or_true]

private theorem viaExcess {c : List ℤ} (h : c ∈ excessRows) : c ∈ degOneCNF pins := by
  simp only [degOneCNF, List.mem_append, h, true_or, or_true]

private theorem viaAnchor {c : List ℤ} (h : c ∈ [[1]]) : c ∈ degOneCNF pins := by
  simp only [degOneCNF, List.mem_append, h, true_or, or_true]

private theorem viaDegree {c : List ℤ} (h : c ∈ degreeRows) : c ∈ degOneCNF pins := by
  simp only [degOneCNF, List.mem_append, h, true_or, or_true]

private theorem viaLeaves {c : List ℤ} (h : c ∈ leavesUsedRows) : c ∈ degOneCNF pins := by
  simp only [degOneCNF, List.mem_append, h, true_or, or_true]

private theorem viaFreeOrder {c : List ℤ} (h : c ∈ freeOrderRows) : c ∈ degOneCNF pins := by
  simp only [degOneCNF, List.mem_append, h, true_or, or_true]

private theorem viaPartnerOrder {c : List ℤ} (h : c ∈ partnerOrderRows) : c ∈ degOneCNF pins := by
  simp only [degOneCNF, List.mem_append, h, true_or, or_true]

private theorem viaLeafPartner {c : List ℤ} (h : c ∈ leafPartnerRows) : c ∈ degOneCNF pins := by
  simp only [degOneCNF, List.mem_append, h, true_or, or_true]

private theorem viaGroupZero {c : List ℤ} (h : c ∈ groupZeroRows) : c ∈ degOneCNF pins := by
  simp only [degOneCNF, List.mem_append, h, true_or, or_true]

private theorem viaRect {c : List ℤ} (h : c ∈ rectRows) : c ∈ degOneCNF pins := by
  simp only [degOneCNF, List.mem_append, h, true_or, or_true]

private theorem viaLex {c : List ℤ} (h : c ∈ lexRows) : c ∈ degOneCNF pins := by
  simp only [degOneCNF, List.mem_append, h, true_or, or_true]

private theorem viaExtra {c : List ℤ} (h : c ∈ extraDegreeRows) : c ∈ degOneCNF pins := by
  simp only [degOneCNF, List.mem_append, h, true_or, or_true]

private theorem viaPins {c : List ℤ} (h : c ∈ pins) : c ∈ degOneCNF pins := by
  simp only [degOneCNF, List.mem_append, h, or_true]

theorem saturation {c : List ℤ} (i : ℕ) (hi : i < 1296)
    (e : archivedCandidateNumbered (wordAtOrdinal i) = c) : c ∈ degOneCNF pins :=
  inPrefix (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e⟩)))

private theorem pairAt_mem (p : ℕ) : ArchiveCoreBlocks.pairAt p ∈ archivedPairKeys := by
  let ij := (archivedCoordPairs[p/36]?).getD ⟨(0,1), by decide⟩
  let a : Fin 6 := ⟨p/6%6, by omega⟩
  let b : Fin 6 := ⟨p%6, by omega⟩
  apply List.mem_flatMap.mpr
  refine ⟨ij, archivedCoordPairs_complete ij, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, ?_⟩
  exact List.mem_map.mpr ⟨b, List.mem_ofFn.mpr ⟨b, rfl⟩, rfl⟩

private theorem fromSupport (p : ℕ) {row : List ℤ}
    (h : row ∈ archiveSupportBlock (ArchiveCoreBlocks.pairAt p)) : row ∈ degOneCNF pins :=
  inPrefix (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_, pairAt_mem p, h⟩)))

private theorem fromCounter (p : ℕ) {row : List ℤ}
    (h : row ∈ numericSequentialBlock 35 1 (supportCounterBase (ArchiveCoreBlocks.pairAt p))
      (supportWordInputId (ArchiveCoreBlocks.pairAt p)) true) : row ∈ degOneCNF pins :=
  fromSupport p (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h)))

theorem supportBack (p : ℕ) {row : List ℤ}
    (eq : supportBackNumberedClause (ArchiveCoreBlocks.pairAt p) = row) : row ∈ degOneCNF pins := by
  subst row
  exact fromSupport p (.head _)

theorem supportForward (p i : ℕ) {row : List ℤ} (hi : i < 36)
    (eq : supportForwardNumberedClause (ArchiveCoreBlocks.pairAt p) i = row) :
    row ∈ degOneCNF pins := by
  subst row
  apply fromSupport p
  exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl
    (List.mem_map_of_mem (List.mem_range.mpr hi))))

private def state (p r : ℕ) (positive : Bool) : ℤ :=
  literal (numericStateNumber (supportCounterBase (ArchiveCoreBlocks.pairAt p)) 1 r 0) positive

theorem supportStart (p r : ℕ) {row : List ℤ} (hr : r < 35)
    (eq : [literal (supportWordInputId (ArchiveCoreBlocks.pairAt p) r) false, state p r true] = row) :
    row ∈ degOneCNF pins := by
  subst row
  apply fromCounter p
  exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, .head _⟩

theorem supportCarry (p r : ℕ) {row : List ℤ} (hr : r + 1 < 35)
    (eq : [state p r false, state p (r + 1) true] = row) : row ∈ degOneCNF pins := by
  subst row
  apply fromCounter p
  refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by omega), List.mem_cons_of_mem _ ?_⟩
  refine List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by decide), List.mem_append.mpr (.inl ?_)⟩
  rw [ite_eq_left hr]
  exact .head _

theorem supportStop (p r : ℕ) {row : List ℤ} (hr : r < 35)
    (eq : [literal (supportWordInputId (ArchiveCoreBlocks.pairAt p) (r + 1)) false, state p r false] = row) :
    row ∈ degOneCNF pins := by
  subst row
  apply fromCounter p
  refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_cons_of_mem _ ?_⟩
  exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by decide), List.mem_append.mpr (.inr (.head _))⟩

theorem projectionLo {c : List ℤ} (r j : ℕ) (hr : r < 17)
    (e : (ArchiveCoreBlocks.counterRow 17 19 9073 projectionCounterId false r)[j]? = some c) :
    c ∈ degOneCNF pins := by
  have hcnt : c ∈ numericSequentialBlock 17 19 9073 projectionCounterId false :=
    List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_of_getElem? e⟩
  exact viaProjection (List.mem_append.mpr (.inl hcnt))

theorem projectionHi {c : List ℤ} (r j : ℕ) (hr : r < 19)
    (e : (ArchiveCoreBlocks.counterRow 19 17 9396 projectionCounterId true r)[j]? = some c) :
    c ∈ degOneCNF pins := by
  have hcnt : c ∈ numericSequentialBlock 19 17 9396 projectionCounterId true :=
    List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_of_getElem? e⟩
  exact viaProjection (List.mem_append.mpr (.inr hcnt))

theorem excessLo {c : List ℤ} (g : Coord) (r j : ℕ) (hr : r < 11)
    (e : (ArchiveCoreBlocks.counterRow 11 19 (9887 + 418 * g.val) (excessId g) false r)[j]? =
      some c) : c ∈ degOneCNF pins := by
  have hcnt : c ∈ numericSequentialBlock 11 19 (9887 + 418 * g.val) (excessId g) false :=
    List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_of_getElem? e⟩
  have he : c ∈ excessRows := List.mem_flatMap.mpr
    ⟨g, List.mem_ofFn.mpr ⟨g, rfl⟩, List.mem_append.mpr (.inl hcnt)⟩
  exact viaExcess he

theorem excessHi {c : List ℤ} (g : Coord) (r j : ℕ) (hr : r < 19)
    (e : (ArchiveCoreBlocks.counterRow 19 11 (9887 + 418 * g.val + 209) (excessId g) true r)[j]? =
      some c) : c ∈ degOneCNF pins := by
  have hcnt : c ∈ numericSequentialBlock 19 11 (9887 + 418 * g.val + 209) (excessId g) true :=
    List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_of_getElem? e⟩
  have he : c ∈ excessRows := List.mem_flatMap.mpr
    ⟨g, List.mem_ofFn.mpr ⟨g, rfl⟩, List.mem_append.mpr (.inr hcnt)⟩
  exact viaExcess he

theorem anchor {c : List ℤ} (e : [1] = c) : c ∈ degOneCNF pins := by
  subst c
  exact viaAnchor (List.mem_singleton_self _)

theorem degreeRow {c : List ℤ} (g : Coord) (a : Fin 6) (p j : ℕ) (hp : p < 64)
    (e : (LatinGap.PairEncoding.degreeRow 1 g a (degreePattern p))[j]? = some c) :
    c ∈ degOneCNF pins := by
  have hrow : c ∈ degreeBlock 1 g a := List.mem_append.mpr (.inl
    (List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, List.mem_of_getElem? e⟩))
  have hd : c ∈ degreeRows := List.mem_flatMap.mpr
    ⟨g, List.mem_ofFn.mpr ⟨g, rfl⟩, List.mem_flatMap.mpr ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, hrow⟩⟩
  exact viaDegree hd

theorem degreeUnit {c : List ℤ} (g : Coord) (a : Fin 6)
    (e : [literal (degreeThresholdNumber g a 0) true] = c) : c ∈ degOneCNF pins := by
  have hrow : c ∈ degreeBlock 1 g a :=
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨0, by decide, e⟩))
  have hd : c ∈ degreeRows := List.mem_flatMap.mpr
    ⟨g, List.mem_ofFn.mpr ⟨g, rfl⟩, List.mem_flatMap.mpr ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, hrow⟩⟩
  exact viaDegree hd

theorem leavesUsed {c : List ℤ} (i j : Coord) (h : i < j) (a b : Fin 6)
    (e : [literal (pairNumber ⟨i, j, h, a, b⟩) true, thr i a 2 true, thr j b 2 true] = c) :
    c ∈ degOneCNF pins := by
  have hk : (⟨i, j, h, a, b⟩ : PairKey 6) ∈ archivedPairKeys := by
    apply List.mem_flatMap.mpr
    refine ⟨⟨(i, j), h⟩, archivedCoordPairs_complete _, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, ?_⟩
    exact List.mem_map.mpr ⟨b, List.mem_ofFn.mpr ⟨b, rfl⟩, rfl⟩
  have hl : c ∈ leavesUsedRows := List.mem_map.mpr ⟨_, hk, e⟩
  exact viaLeaves hl

theorem freeOrder {c : List ℤ} (g : Coord) (a b : Fin 6) (d : Fin 7)
    (hab : (a, b) ∈ freeOrderPairs) (hd : d ∈ highLevels)
    (e : [thr g a d false, thr g b d true] = c) : c ∈ degOneCNF pins := by
  have hl : c ∈ freeOrderRows := List.mem_flatMap.mpr ⟨g, List.mem_ofFn.mpr ⟨g, rfl⟩,
    List.mem_flatMap.mpr ⟨(a, b), hab, List.mem_map.mpr ⟨d, hd, e⟩⟩⟩
  exact viaFreeOrder hl

theorem partnerOrder {c : List ℤ} (g h : Coord) (d : Fin 7)
    (hgh : (g, h) ∈ ([(1, 2), (2, 3)] : List (Coord × Coord))) (hd : d ∈ highLevels)
    (e : [thr g 0 d false, thr h 0 d true] = c) : c ∈ degOneCNF pins := by
  have hl : c ∈ partnerOrderRows :=
    List.mem_flatMap.mpr ⟨(g, h), hgh, List.mem_map.mpr ⟨d, hd, e⟩⟩
  exact viaPartnerOrder hl

theorem leafPartner {c : List ℤ} (g : Coord) (a : Fin 6) (hg : g ∈ partnerGroups)
    (ha : a ∈ freeLabels) (e : [thr g a 2 true] = c) : c ∈ degOneCNF pins := by
  have hl : c ∈ leafPartnerRows := List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨a, ha, e⟩⟩
  exact viaLeafPartner hl

theorem groupZero {c : List ℤ} (g : Coord) (a : Fin 6) (hg : g ∈ partnerGroups)
    (ha : a ∈ freeLabels) (e : [thr g 0 2 true, thr 0 a 2 true] = c) : c ∈ degOneCNF pins := by
  have hl : c ∈ groupZeroRows := List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨a, ha, e⟩⟩
  exact viaGroupZero hl

private theorem inRect {c : List ℤ} (i j : Coord) (h : i < j) (si : ℕ) (a b z : Fin 6)
    (cell : ∀ s, (opposites i j)[si]? = some s → c ∈ rectCell ⟨i, j, h, a, b⟩ s z)
    (hs : ((opposites i j)[si]?).isSome) : c ∈ degOneCNF pins := by
  obtain ⟨s, es⟩ := Option.isSome_iff_exists.mp hs
  have hr : c ∈ rectRows := by
    refine List.mem_flatMap.mpr ⟨⟨(i, j), h⟩, archivedCoordPairs_complete _, ?_⟩
    refine List.mem_flatMap.mpr ⟨s, List.mem_of_getElem? es, ?_⟩
    refine List.mem_flatMap.mpr ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, ?_⟩
    refine List.mem_flatMap.mpr ⟨b, List.mem_ofFn.mpr ⟨b, rfl⟩, ?_⟩
    exact List.mem_flatMap.mpr ⟨z, List.mem_ofFn.mpr ⟨z, rfl⟩, cell s es⟩
  exact viaRect hr

theorem rectPlain {c : List ℤ} (i j : Coord) (h : i < j) (si n : ℕ) (a b z : Fin 6)
    (e : ((opposites i j)[si]?).bind (fun s => (plainDegs[n]?).map
      (rectPlainClause ⟨i, j, h, a, b⟩ s z)) = some c) : c ∈ degOneCNF pins := by
  cases hs : (opposites i j)[si]? with
  | none => simp [hs] at e
  | some s =>
    simp only [hs, Option.bind_some] at e
    cases hn : plainDegs[n]? with
    | none => simp [hn] at e
    | some x =>
      simp only [hn, Option.map_some, Option.some.injEq] at e
      refine inRect i j h si a b z (fun s' es' => ?_) (by simp [hs])
      rw [hs, Option.some.injEq] at es'
      subst es'
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x, List.mem_of_getElem? hn, e⟩))

theorem rectShared {c : List ℤ} (i j : Coord) (h : i < j) (si n : ℕ) (a b z t : Fin 6)
    (e : ((opposites i j)[si]?).bind (fun s => (sharedDegs[n]?).map
      (fun x => rectSharedClause ⟨i, j, h, a, b⟩ s z x t)) = some c) : c ∈ degOneCNF pins := by
  cases hs : (opposites i j)[si]? with
  | none => simp [hs] at e
  | some s =>
    simp only [hs, Option.bind_some] at e
    cases hn : sharedDegs[n]? with
    | none => simp [hn] at e
    | some x =>
      simp only [hn, Option.map_some, Option.some.injEq] at e
      refine inRect i j h si a b z (fun s' es' => ?_) (by simp [hs])
      rw [hs, Option.some.injEq] at es'
      subst es'
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨x, List.mem_of_getElem? hn,
        List.mem_map.mpr ⟨t, List.mem_ofFn.mpr ⟨t, rfl⟩, e⟩⟩))

theorem lex {c : List ℤ} (g : Coord) (a b k : Fin 6) (bits : ℕ) (d : Fin 7)
    (ab : (a, b) ∈ freeOrderPairs) (hb : bits < 2 ^ k.val) (hd : 1 ≤ d.val)
    (e : archiveMinTwoLexClause g a b k bits d = c) : c ∈ degOneCNF pins := by
  have hl : c ∈ lexRows := by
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
  exact viaLex hl

theorem extraDegree {c : List ℤ} (k : Fin 8) (a : Fin 6) (t : ℕ) (ht : t < 64) (d : Fin 7)
    (hd : 1 ≤ d.val) (e : extraRow (extraGroupPairs.get (k.cast extraGroupPairs_length.symm)) a t d = c) :
    c ∈ degOneCNF pins := by
  have hl : c ∈ extraDegreeRows := by
    apply List.mem_flatMap.mpr
    refine ⟨_, List.get_mem _ (k.cast extraGroupPairs_length.symm), ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨t, List.mem_range.mpr ht, ?_⟩
    apply List.mem_map.mpr
    refine ⟨d, ?_, e⟩
    exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨d, rfl⟩, decide_eq_true hd⟩
  exact viaExtra hl

theorem pin {c : List ℤ} (j : ℕ) (e : pins[j]? = some c) : c ∈ degOneCNF pins :=
  viaPins (List.mem_of_getElem? e)

#print axioms supportBack
#print axioms supportCarry
#print axioms excessHi
#print axioms degreeUnit
#print axioms rectPlain
#print axioms rectShared
#print axioms lex
#print axioms extraDegree
#print axioms pin

end LatinGap.PairEncoding.DegreeOne.Mem
