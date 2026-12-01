import ArchiveClosure
import C15Linked
import C16Linked
import C17Linked
import C01Linked
import C02Linked
import C03Linked
import C04Linked
import C05Linked
import C06Linked
import C07Linked
import C08Linked
import C09Linked
import C11Linked
import C12Linked
import C13Linked
import PilotLinked

namespace LatinGap.PairEncoding.AllUsedComplete
open AllUsedArchiveClosure

/-- Every one of the thirteen earlier all-used diagrams has no numbered model. -/
theorem earlier_noModel : ∀ cs ∈ earlierThirteen, NoModel cs := by
  intro cs hcs
  simp only [earlierThirteen, List.mem_cons, List.not_mem_nil, or_false] at hcs
  rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C01Linked.c01_no_numbered_archive_model      -- [111,1012,1103,1220]
  · exact C08Linked.c08_no_numbered_archive_model      -- [111,1012,1103,2220]
  · exact C02Blocks.c02_no_numbered_archive_model      -- [111,1012,1201,1120]
  · exact C03Linked.c03_no_numbered_archive_model      -- [111,1012,1201,1320]
  · exact C04Linked.c04_no_numbered_archive_model      -- [111,1012,1201,2120]
  · exact C07Linked.c07_no_numbered_archive_model      -- [111,1012,1201,2320]
  · exact PilotLinked.pilot_no_numbered_archive_model  -- [111,1012,1203,1320]
  · exact C09Linked.c09_no_numbered_archive_model      -- [111,1012,1203,2120]
  · exact C12Linked.c12_no_numbered_archive_model      -- [111,1012,1203,2320]
  · exact C06Linked.c06_no_numbered_archive_model      -- [111,1012,2201,1220]
  · exact C11Linked.c11_no_numbered_archive_model      -- [111,1012,2201,1320]
  · exact C05Linked.c05_no_numbered_archive_model      -- [111,1012,2201,3120]
  · exact C13Linked.c13_no_numbered_archive_model      -- [111,1012,2203,2320]

/-- **All-used size-17 family, unconditional.** No linear, saturated design of
size 17 with minimum frequency two uses every pair of degree-two labels in
distinct coordinates. All seventeen diagram refutations are kernel-checked. -/
theorem allUsed_seventeen_impossible {D : Design 6} (lin : Linear D)
    (sat : Saturated D) (size : D.card = 17) (min : ∀ x : Label 6, 2 ≤ freq D x)
    (allused : ∀ (i j : Coord) (a b : Fin 6), i ≠ j →
      freq D (i, a) = 2 → freq D (j, b) = 2 → Used D (i, a) (j, b)) : False :=
  impossible lin sat size min allused earlier_noModel
    C15Linked.noNumberedArchiveModel C16Linked.noNumberedArchiveModel
    C17Linked.noNumberedArchiveModel

#print axioms earlier_noModel
#print axioms allUsed_seventeen_impossible

end LatinGap.PairEncoding.AllUsedComplete
