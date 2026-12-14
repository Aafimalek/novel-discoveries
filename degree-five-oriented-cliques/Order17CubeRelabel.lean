import Order17CubeLedger
import Order17HistogramGate

open Finset

namespace DegreeFiveOClique.Census

/-- Realize a certified cube permutation on the whole graph. The split
generator drops degree sorting but keeps every other pin. -/
theorem Covered.relabel {B s row cubes} (cover : Covered B s row cubes)
    (h : Oclique B) (hs : s = 1 ∨ s = 2) (p : PinnedRow B s row)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    ∃ (C : Fin 17 → Fin 17 → Bool) (c : Cube), c ∈ cubes ∧ Oclique C ∧
      (∀ v, v ≠ 0 → outD C v + inD C v = 5) ∧ PinnedRow C s row false ∧
      exteriorFlags C = exteriorFlags B ∧ graphHistogram C = graphHistogram B ∧
      ∀ e ∈ c, hasBack C s e = true := by
  obtain ⟨J,c,hc,hmask,hback⟩ := cover
  obtain ⟨F,h0,hn,ho⟩ := extend_blocks (Equiv.refl _) J
  simp only [Equiv.refl_apply] at hn
  let C (x y) := B (F x) (F y)
  have hout (x) : outD C x = outD B (F x) := (degrees_relabel B F x).1
  have hin (x) : inD C x = inD B (F x) := (degrees_relabel B F x).2
  have hfar (j) : outD C (outsideLabel j) = outD B (outsideLabel (J j)) := by rw [hout,ho]
  have hd' (x) (hx : x ≠ 0) : outD C x + inD C x = 5 := by
    rw [hout,hin]
    exact hd _ fun e => hx (F.injective (e.trans h0.symm))
  have fixed (v : Fin 17) (hv : v.val ≤ 4) : F v = v := by
    by_cases hz : v = 0
    · rw [hz,h0]
    let i : Fin 4 := ⟨v.val-1,by omega⟩
    have he : v = anchorNeighbor i := Fin.ext (by change v.val = v.val-1+1; omega)
    rw [he,hn]
  have off (v : Fin 17) (hv : 4 < v.val) : 4 < (F v).val := by
    by_contra! he
    have eq := F.injective (fixed _ he)
    omega
  have hm (j) : maskCode C s (outsideLabel j) = maskCode B s (outsideLabel j) := by
    have hb (k) : maskAt row k = maskCode B s (outsideLabel k) := by
      rw [maskAt,←p.masks,List.getElem?_ofFn]
      simp [k.isLt]
    rw [←hb j,←hmask j,hb]
    simp only [maskCode,continuationBit,C,hn,ho]
  have hh (k) : hist C k = hist B k := by
    simp only [hist,hfar]
    exact Equiv.sum_comp J (fun j => if outD B (outsideLabel j) = k then (1 : ℤ) else 0)
  refine ⟨C,c,hc,oclique_relabel B F h,hd',?_,?_,by simp only [graphHistogram,hh],?_⟩
  · constructor
    · intro x
      simp only [C,h0,p.anchorOut]
      by_cases hx : x.val ≤ 4
      · rw [fixed _ hx]
      · have := off x (by omega)
        simp [show ¬(F x).val ≤ s by omega,show ¬x.val ≤ s by omega]
    · intro x
      simp only [C,h0,p.anchorIn]
      by_cases hx : x.val ≤ 4
      · rw [fixed _ hx]
      · simp [hx,not_le.mpr (off x (by omega))]
    · intro i j hij
      simp only [C,hn,p.arcs i j hij]
    · intro i
      rw [←p.directions]
      simp only [continuationDegree,hout,hin,hn]
    · simp only [hm,p.masks]
    · intro he; contradiction
  · simp only [exteriorFlags,hfar]
    exact Equiv.sum_comp J (fun j => extreme (outD B (outsideLabel j)))
  · intro e he
    simpa only [hasBack,reverseBit,C,hn,ho] using hback e he

#print axioms Covered.relabel

end DegreeFiveOClique.Census
