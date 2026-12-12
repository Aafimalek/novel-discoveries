import Order17BaseAssertions

open Finset

namespace DegreeFiveOClique.Census

/-- The arc in the direction opposite to the fixed continuation bit. -/
abbrev Back := Fin 4 × Fin 12

def reverseBit (B : Fin 17 → Fin 17 → Bool) (s : Nat) (i : Fin 4) (v : Fin 17) :=
  if (anchorNeighbor i).val ≤ s then B v (anchorNeighbor i) else B (anchorNeighbor i) v

def hasBack (B : Fin 17 → Fin 17 → Bool) (s : Nat) (e : Back) : Bool :=
  reverseBit B s e.1 (outsideLabel e.2)

def options (row : CaseRow) (i j : Fin 4) : List Back :=
  ((List.finRange 12).filter fun k => (maskAt row k).testBit i.val).map fun k => (j,k)

def pathChoices (row : CaseRow) (ij : Fin 4 × Fin 4) :=
  options row ij.1 ij.2 ++ options row ij.2 ij.1

def sameSide (s : Nat) (i j : Fin 4) : Prop :=
  ((anchorNeighbor i).val ≤ s ↔ (anchorNeighbor j).val ≤ s)

private theorem inside_false {B s row} (h : Oclique B) (p : PinnedRow B s row)
    (he : row.edges = []) (i j) : B (anchorNeighbor i) (anchorNeighbor j) = false := by
  by_cases hi : i = j
  · subst i; exact h.1 _
  · simp [p.arcs i j hi,he]

private theorem through {B s row} (h : Oclique B) (p : PinnedRow B s row)
    (he : row.edges = []) {i j} (hs : sameSide s i j)
    {v} (h1 : B (anchorNeighbor i) v = true) (h2 : B v (anchorNeighbor j) = true) :
    ∃ e ∈ pathChoices row (i,j), hasBack B s e = true := by
  unfold sameSide at hs
  have hv : 5 ≤ v.val := by
    by_contra! hv
    by_cases hz : v = 0
    · subst v
      simp only [p.anchorIn,p.anchorOut,decide_eq_true_eq] at h1 h2
      omega
    · let k : Fin 4 := ⟨v.val-1,by omega⟩
      have hk : v = anchorNeighbor k := Fin.ext (by change v.val = v.val-1+1; omega)
      rw [hk,inside_false h p he] at h1
      contradiction
  let k : Fin 12 := ⟨v.val-5,by omega⟩
  have hk : v = outsideLabel k := Fin.ext (by change v.val = v.val-5+5; omega)
  have hm : maskAt row k = maskCode B s (outsideLabel k) := by
    rw [maskAt,←p.masks,List.getElem?_ofFn]
    simp [k.isLt]
  rw [hk] at h1 h2
  by_cases hi : (anchorNeighbor i).val ≤ s
  · have hj := hs.mp hi
    refine ⟨(j,k),List.mem_append.mpr (.inl ?_),by simp [hasBack,reverseBit,hj,h2]⟩
    apply List.mem_map_of_mem
    simp [hm,maskCode_testBit,continuationBit,hi,h1]
  · have hj := mt hs.mpr hi
    refine ⟨(i,k),List.mem_append.mpr (.inr ?_),by simp [hasBack,reverseBit,hi,h1]⟩
    apply List.mem_map_of_mem
    simp [hm,maskCode_testBit,continuationBit,hj,h2]

theorem path_exists {B s row} (h : Oclique B) (p : PinnedRow B s row)
    (he : row.edges = []) {i j} (hne : i ≠ j) (hs : sameSide s i j) :
    ∃ e ∈ pathChoices row (i,j), hasBack B s e = true := by
  have hne' : anchorNeighbor i ≠ anchorNeighbor j := by
    intro e
    have := congrArg Fin.val e
    change i.val+1 = j.val+1 at this
    omega
  have hc := h.2.2 _ _ hne'
  rw [inside_false h p he,inside_false h p he] at hc
  rcases hc with hh | hh | ⟨v,h1,h2⟩ | ⟨v,h1,h2⟩
  · contradiction
  · contradiction
  · exact through h p he hs h1 h2
  · obtain ⟨e,hm,hb⟩ := through h p he (i := j) (j := i) (Iff.symm hs) h1 h2
    exact ⟨e,List.mem_append.mpr (List.mem_append.mp hm).symm,hb⟩

def compatible (row : CaseRow) (e f : Back) : Bool :=
  decide (e.1 = f.1 → row.degrees e.1 ≤ 3 ∧ (e.2 ≠ f.2 → row.degrees e.1 ≤ 2))

theorem back_compatible {B s row} (p : PinnedRow B s row)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) {e f}
    (hu : hasBack B s e = true) (hv : hasBack B s f = true) : compatible row e f = true := by
  obtain ⟨i,j⟩ := e
  obtain ⟨l,k⟩ := f
  apply decide_eq_true
  intro hi
  change i = l at hi
  subst l
  let d (v) : ℤ := if reverseBit B s i v then 1 else 0
  have hp : 0 < (anchorNeighbor i).val := by change 0 < i.val+1; omega
  have h4 : (anchorNeighbor i).val ≤ 4 := by change i.val+1 ≤ 4; omega
  have h0 : d 0 = 1 := by
    by_cases hm : (anchorNeighbor i).val ≤ s <;>
      simp [d,reverseBit,hm,p.anchorIn,p.anchorOut,hp,h4]
  have sum : (∑ v,d v) + row.degrees i = 5 := by
    have ht := hd (anchorNeighbor i) (by intro he; simp [he] at hp)
    rw [←p.directions]
    by_cases hm : (anchorNeighbor i).val ≤ s
    · simpa [d,reverseBit,continuationDegree,hm,inD,outD,a,add_comm] using ht
    · simpa [d,reverseBit,continuationDegree,hm,inD,outD,a] using ht
  have hj : d (outsideLabel j) = 1 := if_pos hu
  have hk : d (outsideLabel k) = 1 := if_pos hv
  have nz (x) : outsideLabel x ≠ 0 := by
    intro e; have := congrArg Fin.val e; change x.val+5 = 0 at this; omega
  have lb (T : Finset (Fin 17)) : (∑ v ∈ T, d v) ≤ ∑ v, d v := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro v _ _
    unfold d
    split <;> decide
  change row.degrees i ≤ 3 ∧ (j ≠ k → row.degrees i ≤ 2)
  constructor
  · have hh := lb {outsideLabel j,0}
    rw [sum_insert (by simp [nz]),sum_singleton,h0,hj] at hh
    omega
  · intro hn
    have hne : outsideLabel j ≠ outsideLabel k := by
      intro e; have := congrArg Fin.val e; change j.val+5=k.val+5 at this; omega
    have hh := lb {outsideLabel j,outsideLabel k,0}
    rw [sum_insert (by simp [nz,hne]),sum_insert (by simp [nz]),sum_singleton,h0,hj,hk] at hh
    omega

#print axioms path_exists
#print axioms back_compatible

end DegreeFiveOClique.Census
