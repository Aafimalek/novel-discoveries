import Order17DegreeSignals

open Finset

namespace DegreeFiveOClique.Census

def rowBit (s : Nat) (row : CaseRow) (v : Fin 17) (i : Fin 4) : Bool :=
  if hn : 0 < v.val ∧ v.val ≤ 4 then
    let j : Fin 4 := ⟨v.val - 1, by omega⟩
    if i = j then false else
      if (anchorNeighbor i).val ≤ s then decide ((i,j) ∈ row.edges)
      else decide ((j,i) ∈ row.edges)
  else (row.masks[v.val-5]?.getD 0).testBit i.val

def anchorRepeats (s : Nat) (row : CaseRow) (v : Fin 17) : ℤ :=
  (∑ i, if rowBit s row v i then (1 : ℤ) else 0) - if v.val ≤ 4 then 0 else 1

theorem rowBit_correct {B s row sorted} (h : Oclique B) (p : PinnedRow B s row sorted)
    {v : Fin 17} (hv : v ≠ 0) (i) : rowBit s row v i = continuationBit B s v i := by
  have hpos := Fin.pos_iff_ne_zero.mpr hv
  unfold rowBit
  split
  · next hn =>
      let j : Fin 4 := ⟨v.val-1,by omega⟩
      have he : v = anchorNeighbor j := Fin.ext (by change v.val = v.val-1+1; omega)
      change (if i = j then false else if _ then decide ((i,j) ∈ row.edges)
        else decide ((j,i) ∈ row.edges)) = _
      rw [he]
      by_cases hi : i = j
      · subst i; simp [continuationBit,h.1]
      · simp [continuationBit,p.arcs _ _ hi,p.arcs _ _ (Ne.symm hi),hi]
  · next hn =>
      let j : Fin 12 := ⟨v.val-5,by omega⟩
      have he : v = outsideLabel j := Fin.ext (by change v.val = v.val-5+5; omega)
      change (maskAt row j).testBit i.val = _
      have hm : maskAt row j = maskCode B s (outsideLabel j) := by
        rw [maskAt,←p.masks,List.getElem?_ofFn]
        simp [j.isLt]
      rw [he,hm,maskCode_testBit]

theorem anchorRepeats_exact {B s row sorted} (h : Oclique B) (hs : s = 1 ∨ s = 2) (p : PinnedRow B s row sorted)
    {v : Fin 17} (hv : v ≠ 0) : anchorRepeats s row v = routeSurplus B v 0 := by
  have near (i : Fin 4) :
      a B 0 (anchorNeighbor i) * a B (anchorNeighbor i) v +
      a B v (anchorNeighbor i) * a B (anchorNeighbor i) 0 =
        if rowBit s row v i then (1 : ℤ) else 0 := by
    have hp : 0 < (anchorNeighbor i).val := by change 0 < i.val + 1; omega
    have h4 : (anchorNeighbor i).val ≤ 4 := by change i.val + 1 ≤ 4; omega
    rw [rowBit_correct h p hv]
    by_cases hi : (anchorNeighbor i).val ≤ s
    · simp [a,p.anchorIn,p.anchorOut,hi,hp,Nat.not_lt.mpr hi,continuationBit]
    · simp [a,p.anchorIn,p.anchorOut,hi,h4,Nat.lt_of_not_ge hi,continuationBit]
  have far (j : Fin 12) :
      a B 0 (outsideLabel j) * a B (outsideLabel j) v +
      a B v (outsideLabel j) * a B (outsideLabel j) 0 = 0 := by
    have hj : 4 < (outsideLabel j).val := by change 4 < j.val + 5; omega
    have hj' : s < (outsideLabel j).val := by omega
    simp [a,p.anchorIn,p.anchorOut,not_le.mpr hj,not_le.mpr hj']
  have direct : a B 0 v + a B v 0 = if v.val ≤ 4 then 1 else 0 := by
    have hp := Fin.pos_iff_ne_zero.mpr hv
    simp only [a,p.anchorIn,p.anchorOut,decide_eq_true_eq]
    split_ifs <;> omega
  have h0 : a B 0 0 = 0 := by simp [a,h.1]
  rw [routeSurplus_symm,routeSurplus,r,direct,sum_anchor_blocks,req,if_neg hv.symm]
  simp only [near,far,h0,zero_mul,mul_zero,add_zero,zero_add,sum_const_zero,anchorRepeats]
  split <;> omega

#print axioms anchorRepeats_exact

end DegreeFiveOClique.Census
