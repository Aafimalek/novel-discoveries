import C14GeometryDeps06

namespace LatinGap.PairEncoding.SupportGeometryFast

open ArchiveCoreBlocks (pairAt)

private theorem fromBlock {codes : List Nat} (p : Nat) {row : List Int}
    (h : row ∈ archiveSupportBlock (pairAt p)) :
    row ∈ archiveAllUsedCNF codes := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  exact ArchiveCoreBlocks.support p i hi

private theorem fromCounter {codes : List Nat} (p : Nat) {row : List Int}
    (h : row ∈ numericSequentialBlock 35 1 (supportCounterBase (pairAt p))
      (supportWordInputId (pairAt p)) true) : row ∈ archiveAllUsedCNF codes :=
  fromBlock p (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h)))

theorem backward {codes : List Nat} (p : Nat) {row : List Int}
    (eq : supportBackNumberedClause (pairAt p) = row) : row ∈ archiveAllUsedCNF codes := by
  subst row
  exact fromBlock p (.head _)

theorem forward {codes : List Nat} (p i : Nat) {row : List Int} (hi : i < 36)
    (eq : supportForwardNumberedClause (pairAt p) i = row) : row ∈ archiveAllUsedCNF codes := by
  subst row
  apply fromBlock p
  exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl
    (List.mem_map_of_mem (List.mem_range.mpr hi))))

private def state (p r : Nat) (positive : Bool) : Int :=
  literal (numericStateNumber (supportCounterBase (pairAt p)) 1 r 0) positive

theorem start {codes : List Nat} (p r : Nat) {row : List Int} (hr : r < 35)
    (eq : [literal (supportWordInputId (pairAt p) r) false, state p r true] = row) :
    row ∈ archiveAllUsedCNF codes := by
  subst row
  apply fromCounter p
  exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, .head _⟩

theorem carry {codes : List Nat} (p r : Nat) {row : List Int} (hr : r + 1 < 35)
    (eq : [state p r false, state p (r + 1) true] = row) :
    row ∈ archiveAllUsedCNF codes := by
  subst row
  apply fromCounter p
  refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by omega), List.mem_cons_of_mem _ ?_⟩
  refine List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by decide), List.mem_append.mpr (.inl ?_)⟩
  rw [ite_eq_left hr]
  exact .head _

theorem stop {codes : List Nat} (p r : Nat) {row : List Int} (hr : r < 35)
    (eq : [literal (supportWordInputId (pairAt p) (r + 1)) false, state p r false] = row) :
    row ∈ archiveAllUsedCNF codes := by
  subst row
  apply fromCounter p
  refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_cons_of_mem _ ?_⟩
  exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by decide), List.mem_append.mpr (.inr (.head _))⟩

#print axioms backward
#print axioms forward
#print axioms start
#print axioms carry
#print axioms stop

end LatinGap.PairEncoding.SupportGeometryFast
