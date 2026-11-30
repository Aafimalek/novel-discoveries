import FamilyTransport

/-! Structural membership of support-block rows in `familyCNF`
(port of `order17-lean-c15-c17-geometry-link/SupportGeometryFast.lean`). -/

namespace LatinGap.PairEncoding.Families.SupportFast
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families

variable {codes : List ℕ} {pins : List (List ℤ)} {case : OverlapCase} {starts : Coord → ℕ}

private theorem fromBlock (p : Nat) {row : List Int}
    (h : row ∈ archiveSupportBlock (ArchiveCoreBlocks.pairAt p)) : row ∈ familyCNF codes pins case starts := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  exact Blocks.support p i hi

private theorem fromCounter (p : Nat) {row : List Int}
    (h : row ∈ numericSequentialBlock 35 1 (supportCounterBase (ArchiveCoreBlocks.pairAt p))
      (supportWordInputId (ArchiveCoreBlocks.pairAt p)) true) : row ∈ familyCNF codes pins case starts :=
  fromBlock p (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h)))

theorem backward (p : Nat) {row : List Int}
    (eq : supportBackNumberedClause (ArchiveCoreBlocks.pairAt p) = row) : row ∈ familyCNF codes pins case starts := by
  subst row
  exact fromBlock p (.head _)

theorem forward (p i : Nat) {row : List Int} (hi : i < 36)
    (eq : supportForwardNumberedClause (ArchiveCoreBlocks.pairAt p) i = row) :
    row ∈ familyCNF codes pins case starts := by
  subst row
  apply fromBlock p
  exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl
    (List.mem_map_of_mem (List.mem_range.mpr hi))))

private def state (p r : Nat) (positive : Bool) : Int :=
  literal (numericStateNumber (supportCounterBase (ArchiveCoreBlocks.pairAt p)) 1 r 0) positive

theorem start (p r : Nat) {row : List Int} (hr : r < 35)
    (eq : [literal (supportWordInputId (ArchiveCoreBlocks.pairAt p) r) false, state p r true] = row) :
    row ∈ familyCNF codes pins case starts := by
  subst row
  apply fromCounter p
  exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, .head _⟩

theorem carry (p r : Nat) {row : List Int} (hr : r + 1 < 35)
    (eq : [state p r false, state p (r + 1) true] = row) :
    row ∈ familyCNF codes pins case starts := by
  subst row
  apply fromCounter p
  refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by omega), List.mem_cons_of_mem _ ?_⟩
  refine List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by decide), List.mem_append.mpr (.inl ?_)⟩
  rw [ite_eq_left hr]
  exact .head _

theorem stop (p r : Nat) {row : List Int} (hr : r < 35)
    (eq : [literal (supportWordInputId (ArchiveCoreBlocks.pairAt p) (r + 1)) false, state p r false] = row) :
    row ∈ familyCNF codes pins case starts := by
  subst row
  apply fromCounter p
  refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_cons_of_mem _ ?_⟩
  exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by decide), List.mem_append.mpr (.inr (.head _))⟩

#print axioms backward
#print axioms forward
#print axioms start
#print axioms carry
#print axioms stop

end LatinGap.PairEncoding.Families.SupportFast
