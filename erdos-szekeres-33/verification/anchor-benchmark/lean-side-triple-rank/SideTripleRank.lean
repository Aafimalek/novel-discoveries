/- Static proof draft extending the weighted pair rank to the actual
length>=4 state keys. No compiler has run on this module. -/
import SidePairRank

namespace ES33.EndpointConcrete.SideRankSpec

open ES33.Numbering
open OrientationRank (before after gtLabels)
open WeightedRank

private def thirdRow {n : Nat} (f : Side) (L : Nat) (a b : Fin n) : List (Key n) :=
  (gtLabels b (List.finRange n)).flatMap (tripleLeaf f L a b)

private theorem triple_owners {n : Nat} (f : Side) (L d : Nat)
    {a b c x y z : Fin n}
    (h : stateKey f d a b c ∈ tripleLeaf f L x y z) : x=a ∧ y=b ∧ z=c := by
  obtain ⟨j,_,e⟩ := List.mem_map.mp h
  cases f with
  | cap => exact (EndpointVar.capLast.inj e).2
  | cup => exact (EndpointVar.cupFirst.inj e).2

private theorem tripleLeaf_mem {n : Nat} (f : Side) {L d : Nat} {a b c : Fin n}
    (hd : 4≤d) (hw : d≤min L (width3 f a b c)) :
    stateKey f d a b c ∈ tripleLeaf f L a b c :=
  List.mem_map.mpr ⟨d,mem_inclusive_iff.mpr ⟨hd,hw⟩,rfl⟩

private theorem thirdRow_mem {n : Nat} (f : Side) {L d : Nat} {a b c : Fin n}
    (hbc : b<c) (hd : 4≤d) (hw : d≤min L (width3 f a b c)) :
    stateKey f d a b c ∈ thirdRow f L a b :=
  List.mem_flatMap.mpr ⟨c,List.mem_filter.mpr ⟨List.mem_finRange c,decide_eq_true hbc⟩,
    tripleLeaf_mem f hd hw⟩

private theorem thirdRow_length {n : Nat} (f : Side) (L : Nat) (a b : Fin n) :
    (thirdRow f L a b).length = secondTripleWeight f L a b := by
  simp only [thirdRow,gt_range,List.length_flatMap,tripleLeaf_length,secondTripleWeight]

private theorem tripleLeaf_rank {n : Nat} (f : Side) {L d : Nat} {a b c : Fin n}
    (hd : 4≤d) (hw : d≤min L (width3 f a b c)) :
    (tripleLeaf f L a b c).idxOf (stateKey f d a b c) = d-4 := by
  apply idxOf_inclusive_map (fun j => stateKey f j a b c) _ hd hw
  intro x y e
  cases f with
  | cap => exact (EndpointVar.capLast.inj e).1
  | cup => exact (EndpointVar.cupFirst.inj e).1

private theorem thirdRow_rank {n : Nat} (f : Side) {L d : Nat} {a b c : Fin n}
    (hbc : b<c) (hd : 4≤d) (hw : d≤min L (width3 f a b c)) :
    (thirdRow f L a b).idxOf (stateKey f d a b c) =
      ((gtLabels b (before c)).map (tripleWeight f L a b)).sum + (d-4) := by
  have hn : ∀ z ∈ gtLabels b (before c), stateKey f d a b c ∉ tripleLeaf f L a b z := by
    intro z hz hzkey
    have e := (triple_owners f L d hzkey).2.2
    subst z
    exact Fin.lt_irrefl _ (before_lt (List.mem_filter.mp hz).1)
  unfold thirdRow
  rw [gt_split hbc,idxOf_flatMap_block (tripleLeaf f L a b) _ _ c hn (tripleLeaf_mem f hd hw),
    tripleLeaf_rank f hd hw]
  simp only [tripleLeaf_length]

private theorem triplePart_mem {n : Nat} (f : Side) {L d : Nat} {a b c : Fin n}
    (hab : a<b) (hbc : b<c) (hd : 4≤d) (hw : d≤min L (width3 f a b c)) :
    stateKey f d a b c ∈ triplePart n f L := by
  change stateKey f d a b c ∈ ordered2 n (thirdRow f L)
  unfold ordered2
  exact List.mem_flatMap.mpr ⟨a,List.mem_finRange a,List.mem_flatMap.mpr
    ⟨b,List.mem_filter.mpr ⟨List.mem_finRange b,decide_eq_true hab⟩,thirdRow_mem f hbc hd hw⟩⟩

theorem triplePart_rank {n : Nat} (f : Side) {L d : Nat} {a b c : Fin n}
    (hab : a<b) (hbc : b<c) (hd : 4≤d) (hw : d≤min L (width3 f a b c)) :
    (triplePart n f L).idxOf (stateKey f d a b c) = triplePrefix f L a b c + (d-4) := by
  have own : ∀ x y, stateKey f d a b c ∈ thirdRow f L x y → x=a ∧ y=b := by
    intro x y h
    obtain ⟨z,_,hm⟩ := List.mem_flatMap.mp h
    have e := triple_owners f L d hm
    exact ⟨e.1,e.2.1⟩
  change (ordered2 n (thirdRow f L)).idxOf (stateKey f d a b c) = _
  rw [idxOf_ordered2 n (thirdRow f L) hab (thirdRow_mem f hbc hd hw) own,
    thirdRow_rank f hbc hd hw]
  simp only [triplePrefix,thirdRow_length,Nat.add_assoc]
  rfl

private theorem state_not_pair {n : Nat} (f : Side) (L d : Nat) (a b c : Fin n) :
    stateKey f d a b c ∉ pairPart n f L := by
  intro h
  obtain ⟨x,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,e⟩ := List.mem_map.mp h
  cases f <;> simp [pairKey,stateKey] at e

theorem side_triple_rank {n : Nat} (f : Side) {L d : Nat} {a b c : Fin n}
    (hab : a<b) (hbc : b<c) (hd : 4≤d) (hw : d≤min L (width3 f a b c)) :
    (sideDictionary n L f).idxOf (stateKey f d a b c) =
      totalPairs n L + triplePrefix f L a b c + (d-4) := by
  rw [side_dictionary_split,List.idxOf_append,ite_eq_right (state_not_pair f L d a b c),
    pairPart_length,triplePart_rank f hab hbc hd hw]
  omega

private theorem sideTriple_mem {n : Nat} (f : Side) {L d : Nat} {a b c : Fin n}
    (hab : a<b) (hbc : b<c) (hd : 4≤d) (hw : d≤min L (width3 f a b c)) :
    stateKey f d a b c ∈ sideDictionary n L f := by
  rw [side_dictionary_split]
  exact List.mem_append.mpr (Or.inr (triplePart_mem f hab hbc hd hw))

private theorem state_not_sign {n : Nat} (f : Side) (d : Nat) (a b c : Fin n) :
    stateKey f d a b c ∉ signPart n := by
  intro h
  obtain ⟨⟨x,y,z⟩,_,e⟩ := List.mem_map.mp h
  cases f <;> simp [stateKey] at e

private theorem cup_state_not_cap {n : Nat} (L d : Nat) (a b c : Fin n) :
    stateKey .cup d a b c ∉ sideDictionary n L .cap := by
  rw [side_dictionary_split]
  intro H
  rcases List.mem_append.mp H with H|H
  · obtain ⟨x,_,H⟩ := List.mem_flatMap.mp H
    obtain ⟨y,_,H⟩ := List.mem_flatMap.mp H
    obtain ⟨j,_,e⟩ := List.mem_map.mp H
    simp [pairKey,stateKey] at e
  · obtain ⟨x,_,H⟩ := List.mem_flatMap.mp H
    obtain ⟨y,_,H⟩ := List.mem_flatMap.mp H
    obtain ⟨z,_,H⟩ := List.mem_flatMap.mp H
    obtain ⟨j,_,e⟩ := List.mem_map.mp H
    simp [stateKey] at e

/-- Exact length>=4 state IDs in the full production dictionary. -/
theorem tripleIds_correct (n A B : Nat) : TripleIdsCorrect n A B := by
  intro f d a b c hab hbc hd hw
  cases f with
  | cap =>
    change ((signPart n ++ sideDictionary n A .cap) ++ sideDictionary n B .cup).idxOf
      (stateKey .cap d a b c) + 1 = _
    have hw' : d≤min A (width3 .cap a b c) := hw
    rw [List.append_assoc,idxOf_append_block _ _ _ (state_not_sign .cap d a b c)
      (sideTriple_mem .cap hab hbc hd hw'),signPart_length,
      side_triple_rank .cap hab hbc hd hw']
    simp only [tripleId,sideBase,sideLimit,Nat.add_assoc]
  | cup =>
    change ((signPart n ++ sideDictionary n A .cap) ++ sideDictionary n B .cup).idxOf
      (stateKey .cup d a b c) + 1 = _
    have hw' : d≤min B (width3 .cup a b c) := hw
    have hno : stateKey .cup d a b c ∉ signPart n ++ sideDictionary n A .cap := by
      intro h
      rcases List.mem_append.mp h with h|h
      · exact state_not_sign .cup d a b c h
      · exact cup_state_not_cap A d a b c h
    rw [List.idxOf_append,ite_eq_right hno,List.length_append,signPart_length,
      side_dictionary_length,side_triple_rank .cup hab hbc hd hw']
    simp only [tripleId,sideBase,sideLimit]
    omega

#print axioms triplePart_rank
#print axioms side_triple_rank
#print axioms tripleIds_correct

end ES33.EndpointConcrete.SideRankSpec
