import Order17PinnedRow
import Order17Repeats

open Finset
open scoped BigOperators

namespace DegreeFiveOClique.Census

def extreme (d : ℤ) : ℤ := if d = 1 ∨ d = 4 then 1 else 0

def exteriorFlags (B : Fin 17 → Fin 17 → Bool) : ℤ :=
  ∑ j, extreme (outD B (outsideLabel j))

def rowFlags (row : CaseRow) : ℤ := ∑ i, extreme (row.degrees i)

theorem PinnedRow.anchor_degrees {B s row sorted} (p : PinnedRow B s row sorted) (hs : s = 1 ∨ s = 2) :
    outD B 0 = s ∧ inD B 0 = 4 - (s : ℤ) := by
  simp only [outD,inD,a,p.anchorOut,p.anchorIn]
  rcases hs with rfl | rfl <;> decide

theorem row_flags_exact {B s row sorted} (p : PinnedRow B s row sorted)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    (((univ.erase 0).filter (fun x => outD B x = 1 ∨ outD B x = 4)).card : ℤ) =
      rowFlags row + exteriorFlags B := by
  let f (x : Fin 17) := if x = 0 then (0 : ℤ) else extreme (outD B x)
  have he : (∑ x, f x) = ∑ x ∈ univ.erase 0, extreme (outD B x) := by
    rw [← sum_erase_add _ _ (mem_univ (0 : Fin 17))]
    simp only [f,if_pos rfl,add_zero]
    exact sum_congr rfl fun x hx => if_neg (ne_of_mem_erase hx)
  have hc : (∑ x ∈ univ.erase 0, extreme (outD B x)) =
      (((univ.erase 0).filter (fun x => outD B x = 1 ∨ outD B x = 4)).card : ℤ) := by
    simp [extreme,← sum_filter]
  rw [←hc,←he,sum_anchor_blocks f]
  have near (i : Fin 4) : f (anchorNeighbor i) = extreme (row.degrees i) := by
    have hn : anchorNeighbor i ≠ 0 := by
      intro he; have := congrArg Fin.val he; change i.val+1=0 at this; omega
    have sumD := hd _ hn
    rw [←p.directions]
    simp only [f,if_neg hn,continuationDegree]
    split
    · rfl
    · unfold extreme
      have he : outD B (anchorNeighbor i) = 1 ∨ outD B (anchorNeighbor i) = 4 ↔
          inD B (anchorNeighbor i) = 1 ∨ inD B (anchorNeighbor i) = 4 := by omega
      simp [he]
  have far (j : Fin 12) : f (outsideLabel j) = extreme (outD B (outsideLabel j)) := by
    apply if_neg
    intro he; have := congrArg Fin.val he; change j.val+5=0 at this; omega
  simp only [near,far,f,if_pos rfl,zero_add,rowFlags,exteriorFlags]

/-- The exterior Boolean flag budget of the base row and the exact
residual cap used when the strengthened formula fixes the flag count. -/
theorem row_budget {B s row sorted} (h : Oclique B) (hs : s = 1 ∨ s = 2) (p : PinnedRow B s row sorted)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    exteriorFlags B ≤ 3 - (if s = 1 then 1 else 0) - rowFlags row ∧
    pairSum (univ.erase 0) (routeSurplus B) =
      6 - ((s : ℤ) - 2)^2 - 2 * (rowFlags row + exteriorFlags B) -
      ((∑ i, row.degrees i) - 12) := by
  obtain ⟨ho,hi⟩ := p.anchor_degrees hs
  have hz : outD B 0 + inD B 0 = 4 := by omega
  have h4 : s ≤ 4 := by omega
  have hb := continuationDegree_budget B h h4 p.anchorOut p.anchorIn hz hd
  dsimp only at hb
  rw [ho,row_flags_exact p hd] at hb
  constructor
  · rcases hs with rfl | rfl <;> norm_num at hb ⊢ <;> omega
  · rw [order17_repeatCount B h h4 p.anchorOut p.anchorIn hz hd,repeatCap,ho,
      row_flags_exact p hd]
    simp only [p.directions]

#print axioms row_budget

end DegreeFiveOClique.Census
