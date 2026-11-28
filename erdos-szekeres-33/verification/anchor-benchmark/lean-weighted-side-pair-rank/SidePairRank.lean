/- Static actual weighted pair-rank hinge. No compiler has run. -/
import WeightedRank
import SideRankSpec
import ActualGoodRows

namespace ES33.EndpointConcrete.SideRankSpec

open ES33.Numbering
open OrientationRank (before after gtLabels firstWeight secondWeight)
open WeightedRank

def pairLeaf {n : Nat} (f : Side) (L : Nat) (a c : Fin n) : List (Key n) :=
  (inclusive 2 (min L (width2 a c))).map (fun d => pairKey f d a c)

def tripleLeaf {n : Nat} (f : Side) (L : Nat) (a b c : Fin n) : List (Key n) :=
  (inclusive 4 (min L (width3 f a b c))).map (fun d => stateKey f d a b c)

def pairPart (n : Nat) (f : Side) (L : Nat) : List (Key n) :=
  ordered2 n (pairLeaf f L)

def triplePart (n : Nat) (f : Side) (L : Nat) : List (Key n) :=
  ordered3 n (tripleLeaf f L)

def signPart (n : Nat) : List (Key n) :=
  (triples n).map (fun (a,b,c) => .sign a b c)

/-- Reassociated actual generator, preserving all block orders. -/
theorem side_dictionary_split (n L : Nat) (f : Side) :
    sideDictionary n L f = pairPart n f L ++ triplePart n f L := by
  change (pairs n).flatMap (fun (a,c) => pairLeaf f L a c) ++
      (triples n).flatMap (fun (a,b,c) => tripleLeaf f L a b c) =
        ordered2 n (pairLeaf f L) ++ ordered3 n (tripleLeaf f L)
  rw [from_pairs n (pairLeaf f L),from_triples n (tripleLeaf f L)]

theorem pairLeaf_length {n : Nat} (f : Side) (L : Nat) (a c : Fin n) :
    (pairLeaf f L a c).length = pairWeight L a c := by
  unfold pairLeaf pairWeight
  rw [List.length_map,inclusive_length]
  omega

theorem tripleLeaf_length {n : Nat} (f : Side) (L : Nat) (a b c : Fin n) :
    (tripleLeaf f L a b c).length = tripleWeight f L a b c := by
  unfold tripleLeaf tripleWeight
  rw [List.length_map,inclusive_length]
  omega

theorem pairPart_length (n L : Nat) (f : Side) :
    (pairPart n f L).length = totalPairs n L := by
  simp only [pairPart,ordered2,List.length_flatMap,gt_range,pairLeaf_length,
    totalPairs]
  rfl

theorem triplePart_length (n L : Nat) (f : Side) :
    (triplePart n f L).length = totalTriples n f L := by
  simp only [triplePart,ordered3,ordered2,List.length_flatMap,gt_range,tripleLeaf_length,
    totalTriples]
  rfl

/-- The orientation base preceding the cap dictionary is the exact
weight count, not an assumed binomial numeral. -/
theorem signPart_length (n : Nat) : (signPart n).length = totalSigns n := by
  have ht : triples n =
      ordered2 n (fun a b => (after b).map (fun c => (a,b,c))) := by
    calc
      _ = (pairs n).flatMap (fun (a,b) => (after b).map (fun c => (a,b,c))) := by
        unfold triples
        apply congrArg (fun g => (pairs n).flatMap g)
        funext t
        rcases t with ⟨a,b⟩
        change (gtLabels b (List.finRange n)).map _ = _
        rw [gt_range]
      _ = _ := from_pairs n (fun a b => (after b).map (fun c => (a,b,c)))
  unfold signPart
  rw [List.length_map,ht]
  simp only [ordered2,List.length_flatMap,List.length_map,after_length,gt_range,
    totalSigns]
  rfl

theorem side_dictionary_length (n L : Nat) (f : Side) :
    (sideDictionary n L f).length = totalPairs n L + totalTriples n f L := by
  rw [side_dictionary_split,List.length_append,pairPart_length,triplePart_length]

private theorem owners {n : Nat} (f : Side) (L d : Nat)
    {a c x y : Fin n} (h : pairKey f d a c ∈ pairLeaf f L x y) : x=a ∧ y=c := by
  obtain ⟨j,_,e⟩ := List.mem_map.mp h
  cases f with
  | cap => exact (EndpointVar.capPair.inj e).2
  | cup => exact (EndpointVar.cupPair.inj e).2

private theorem pairLeaf_mem {n : Nat} (f : Side) {L d : Nat} {a c : Fin n}
    (hd : 2≤d) (hwidth : d≤min L (width2 a c)) :
    pairKey f d a c ∈ pairLeaf f L a c :=
  List.mem_map.mpr ⟨d,mem_inclusive_iff.mpr ⟨hd,hwidth⟩,rfl⟩

private theorem pairPart_mem {n : Nat} (f : Side) {L d : Nat} {a c : Fin n}
    (hac : a<c) (hd : 2≤d) (hwidth : d≤min L (width2 a c)) :
    pairKey f d a c ∈ pairPart n f L := by
  unfold pairPart ordered2
  exact List.mem_flatMap.mpr
    ⟨a,List.mem_finRange a,List.mem_flatMap.mpr
      ⟨c,List.mem_filter.mpr ⟨List.mem_finRange c,decide_eq_true hac⟩,pairLeaf_mem f hd hwidth⟩⟩

private theorem pairLeaf_rank {n : Nat} (f : Side) {L d : Nat} {a c : Fin n}
    (hd : 2≤d) (hwidth : d≤min L (width2 a c)) :
    (pairLeaf f L a c).idxOf (pairKey f d a c) = d-2 := by
  apply idxOf_inclusive_map (fun j => pairKey f j a c) _ hd hwidth
  intro x y e
  cases f with
  | cap => exact (EndpointVar.capPair.inj e).1
  | cup => exact (EndpointVar.cupPair.inj e).1

theorem pairPart_rank {n : Nat} (f : Side) {L d : Nat} {a c : Fin n}
    (hac : a<c) (hd : 2≤d) (hwidth : d≤min L (width2 a c)) :
    (pairPart n f L).idxOf (pairKey f d a c) = pairPrefix L a c + (d-2) := by
  unfold pairPart pairPrefix
  rw [idxOf_ordered2 n (pairLeaf f L) hac (pairLeaf_mem f hd hwidth)
      (fun _ _ h => owners f L d h),pairLeaf_rank f hd hwidth]
  simp only [pairLeaf_length,Nat.add_assoc]
  rfl

theorem side_pair_rank {n : Nat} (f : Side) {L d : Nat} {a c : Fin n}
    (hac : a<c) (hd : 2≤d) (hwidth : d≤min L (width2 a c)) :
    (sideDictionary n L f).idxOf (pairKey f d a c) = pairPrefix L a c + (d-2) := by
  rw [side_dictionary_split,List.idxOf_append,ite_eq_left (pairPart_mem f hac hd hwidth)]
  exact pairPart_rank f hac hd hwidth

private theorem sidePair_mem {n : Nat} (f : Side) {L d : Nat} {a c : Fin n}
    (hac : a<c) (hd : 2≤d) (hwidth : d≤min L (width2 a c)) :
    pairKey f d a c ∈ sideDictionary n L f := by
  rw [side_dictionary_split]
  exact List.mem_append.mpr (Or.inl (pairPart_mem f hac hd hwidth))

private theorem pair_not_sign {n : Nat} (f : Side) (d : Nat) (a c : Fin n) :
    pairKey f d a c ∉ signPart n := by
  intro h
  obtain ⟨⟨x,y,z⟩,_,e⟩ := List.mem_map.mp h
  cases f <;> simp [pairKey] at e

private theorem cup_pair_not_cap {n : Nat} (L d : Nat) (a c : Fin n) :
    pairKey .cup d a c ∉ sideDictionary n L .cap := by
  rw [side_dictionary_split]
  intro H
  rcases List.mem_append.mp H with H|H
  · obtain ⟨x,_,H⟩ := List.mem_flatMap.mp H
    obtain ⟨y,_,H⟩ := List.mem_flatMap.mp H
    obtain ⟨j,_,e⟩ := List.mem_map.mp H
    simp [pairKey] at e
  · obtain ⟨x,_,H⟩ := List.mem_flatMap.mp H
    obtain ⟨y,_,H⟩ := List.mem_flatMap.mp H
    obtain ⟨z,_,H⟩ := List.mem_flatMap.mp H
    obtain ⟨j,_,e⟩ := List.mem_map.mp H
    simp [pairKey,stateKey] at e

/-- Both side pair IDs have the specified rank in the full dictionary
for every guarded d, not just in an isolated side table. -/
theorem pairIds_correct (n A B : Nat) : PairIdsCorrect n A B := by
  intro f d a c hac hd hw
  cases f with
  | cap =>
    change ((signPart n ++ sideDictionary n A .cap) ++ sideDictionary n B .cup).idxOf
      (pairKey .cap d a c) + 1 = _
    have hw' : d≤min A (width2 a c) := hw
    rw [List.append_assoc,idxOf_append_block _ _ _ (pair_not_sign .cap d a c)
      (sidePair_mem .cap hac hd hw'),signPart_length,side_pair_rank .cap hac hd hw']
    simp only [pairId,sideBase,sideLimit,Nat.add_assoc]
  | cup =>
    change ((signPart n ++ sideDictionary n A .cap) ++ sideDictionary n B .cup).idxOf
      (pairKey .cup d a c) + 1 = _
    have hw' : d≤min B (width2 a c) := hw
    have hno : pairKey .cup d a c ∉ signPart n ++ sideDictionary n A .cap := by
      intro h
      rcases List.mem_append.mp h with h|h
      · exact pair_not_sign .cup d a c h
      · exact cup_pair_not_cap A d a c h
    rw [List.idxOf_append,ite_eq_right hno,List.length_append,signPart_length,
      side_dictionary_length,side_pair_rank .cup hac hd hw']
    simp only [pairId,sideBase,sideLimit]
    omega

#print axioms side_dictionary_split
#print axioms side_dictionary_length
#print axioms signPart_length
#print axioms pairPart_rank
#print axioms side_pair_rank
#print axioms pairIds_correct

end ES33.EndpointConcrete.SideRankSpec
