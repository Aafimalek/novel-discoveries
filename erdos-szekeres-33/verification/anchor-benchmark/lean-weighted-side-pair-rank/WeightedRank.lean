/- Static reusable weighted lexicographic block lemmas. No Lean run. -/
import OrientationRank
import Init.Data.List.Nat.Pairwise
import Init.Data.List.Nat.Range

namespace ES33.EndpointConcrete.WeightedRank

open OrientationRank (before after gtLabels)

-- Structural range helpers from the checked OrientationRank proof,
-- repeated here under public names for higher weighted layers.
private theorem val_get {n k : Nat} (hk : k < (List.finRange n).length) :
    ((List.finRange n)[k]).val = k := by simp [List.getElem_finRange]

private theorem before_length {n : Nat} (i : Fin n) : (before i).length = i.val := by
  simp [before,Nat.min_eq_left (Nat.le_of_lt i.isLt)]

theorem after_length {n : Nat} (i : Fin n) :
    (after i).length = n-(i.val+1) := by
  simp [after]

theorem before_lt {n : Nat} {i x : Fin n} (h : x ∈ before i) : x<i := by
  obtain ⟨k,hk,e⟩ := List.mem_take_iff_getElem.mp h
  have hkn : k < (List.finRange n).length := Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)
  have hki := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
  have hval := (val_get hkn).symm.trans (congrArg (fun y : Fin n => y.val) e)
  change x.val<i.val
  omega

private theorem lt_after {n : Nat} {i x : Fin n} (h : x ∈ after i) : i<x := by
  obtain ⟨k,hk,e⟩ := List.mem_drop_iff_getElem.mp h
  have hkn : (i.val+1)+k < (List.finRange n).length := by omega
  have hval := (val_get hkn).symm.trans (congrArg (fun y : Fin n => y.val) e)
  change i.val<x.val
  omega

theorem fin_split {n : Nat} (i : Fin n) :
    List.finRange n = before i ++ (i :: after i) := by
  have h : i.val < (List.finRange n).length := by simp
  have e : (List.finRange n)[i.val] = i := Fin.ext (val_get h)
  calc
    List.finRange n = before i ++ (List.finRange n).drop i.val :=
      (List.take_append_drop i.val (List.finRange n)).symm
    _ = _ := by
      rw [List.drop_eq_getElem_cons h,e]
      rfl

theorem gt_split {n : Nat} {i j : Fin n} (h : i<j) :
    gtLabels i (List.finRange n) =
      gtLabels i (before j) ++ (j :: gtLabels i (after j)) := by
  calc
    _ = gtLabels i (before j ++ (j :: after j)) := congrArg (gtLabels i) (fin_split j)
    _ = _ := by simp [gtLabels,h]

private theorem gt_after_self {n : Nat} (i : Fin n) :
    gtLabels i (after i) = after i := by
  apply List.filter_eq_self.mpr
  exact fun _ h => decide_eq_true (lt_after h)

private theorem gt_before_self {n : Nat} (i : Fin n) :
    gtLabels i (before i ++ [i]) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx H
  have e := List.mem_append.mp hx
  rcases e with h | h
  · exact (Fin.lt_asymm (before_lt h)) (of_decide_eq_true H)
  · have ex := List.mem_singleton.mp h
    subst x
    exact (Fin.lt_irrefl _) (of_decide_eq_true H)

theorem gt_range {n : Nat} (i : Fin n) : gtLabels i (List.finRange n) = after i := by
  have hs : List.finRange n = (before i ++ [i]) ++ after i := by
    rw [List.append_assoc,List.singleton_append]
    exact fin_split i
  calc
    _ = gtLabels i ((before i ++ [i]) ++ after i) := congrArg (gtLabels i) hs
    _ = gtLabels i (before i ++ [i]) ++ gtLabels i (after i) := by simp only [gtLabels,List.filter_append]
    _ = _ := by rw [gt_before_self,gt_after_self,List.nil_append]

/-- Index inside a known block, even if duplicates elsewhere exist.
Only the earlier prefix must avoid the queried key. -/
theorem idxOf_append_block {V : Type} [BEq V] [LawfulBEq V] {key : V}
    (l mid r : List V) (hL : key ∉ l) (hM : key ∈ mid) :
    (l ++ (mid ++ r)).idxOf key = l.length + mid.idxOf key := by
  rw [List.idxOf_append,ite_eq_right hL,List.idxOf_append,ite_eq_left hM,Nat.add_comm]

/-- Weighted-prefix index for any family of concatenated blocks.
The weights are lengths; they need not be equal or positive. -/
theorem idxOf_flatMap_block {U V : Type} [BEq V] [LawfulBEq V] {key : V}
    (f : U → List V) (pre post : List U) (u : U)
    (hpre : ∀ x ∈ pre, key ∉ f x) (hm : key ∈ f u) :
    ((pre ++ (u :: post)).flatMap f).idxOf key =
      (pre.map (fun x => (f x).length)).sum + (f u).idxOf key := by
  have hn : key ∉ pre.flatMap f := by
    intro H
    obtain ⟨x,hx,hk⟩ := List.mem_flatMap.mp H
    exact hpre x hx hk
  rw [List.flatMap_append,List.flatMap_cons,
    idxOf_append_block _ _ _ hn hm,List.length_flatMap]

theorem inclusive_length (lo hi : Nat) :
    (inclusive lo hi).length = hi+1-lo := by
  simp [inclusive]

/-- Rank in a single ordered consecutive-length block, with no
assumption about keys in other blocks. -/
theorem idxOf_inclusive_map {V : Type} [BEq V] [LawfulBEq V]
    (f : Nat → V) (inj : ∀ x y, f x = f y → x=y)
    {lo hi d : Nat} (hlo : lo≤d) (hhi : d≤hi) :
    ((inclusive lo hi).map f).idxOf (f d) = d-lo := by
  have hk : d-lo < ((inclusive lo hi).map f).length := by
    rw [List.length_map,inclusive_length]
    omega
  have hn : ((inclusive lo hi).map f).Nodup := by
    unfold inclusive
    rw [List.map_map]
    exact List.Pairwise.map (f ∘ (fun i => i+lo))
      (fun x y hxy e => hxy (by
        have he := inj (x+lo) (y+lo) e
        omega)) List.nodup_range
  have he : ((inclusive lo hi).map f)[d-lo] = f d := by
    simp only [inclusive,List.getElem_map,List.getElem_range]
    rw [show d-lo+lo=d by omega]
  have H := hn.idxOf_getElem (d-lo) hk
  rw [he] at H
  exact H

def ordered2 {V : Type} (n : Nat) (leaf : Fin n → Fin n → List V) : List V :=
  (List.finRange n).flatMap (fun a => (gtLabels a (List.finRange n)).flatMap (leaf a))

def ordered3 {V : Type} (n : Nat) (leaf : Fin n → Fin n → Fin n → List V) : List V :=
  ordered2 n (fun a b => (gtLabels b (List.finRange n)).flatMap (leaf a b))

/-- Regroup the actual pair generator without changing order. -/
theorem from_pairs {V : Type} (n : Nat) (leaf : Fin n → Fin n → List V) :
    (pairs n).flatMap (fun (a,b) => leaf a b) = ordered2 n leaf := by
  unfold pairs ordered2 gtLabels
  simp only [List.flatMap_assoc,List.flatMap_map]

/-- Regroup the actual triple generator without changing order. -/
theorem from_triples {V : Type} (n : Nat) (leaf : Fin n → Fin n → Fin n → List V) :
    (triples n).flatMap (fun (a,b,c) => leaf a b c) = ordered3 n leaf := by
  calc
    _ = (pairs n).flatMap
      (fun (a,b) => (gtLabels b (List.finRange n)).flatMap (leaf a b)) := by
        unfold triples gtLabels
        rw [List.flatMap_assoc]
        apply congrArg (fun g => (pairs n).flatMap g)
        funext t
        rcases t with ⟨a,b⟩
        simp only [List.flatMap_map]
    _ = _ := from_pairs n (fun a b => (gtLabels b (List.finRange n)).flatMap (leaf a b))

/-- Two-stage weighted rank under the uniqueness of the parent ordered
pair for this queried key. Reusable with a third-level leaf family. -/
theorem idxOf_ordered2 {V : Type} [BEq V] [LawfulBEq V] (n : Nat)
    (leaf : Fin n → Fin n → List V) {a b : Fin n} {key : V}
    (hab : a<b) (hmem : key ∈ leaf a b)
    (owners : ∀ x y, key ∈ leaf x y → x=a ∧ y=b) :
    (ordered2 n leaf).idxOf key =
      ((before a).map (fun x => ((after x).map (fun y => (leaf x y).length)).sum)).sum +
      (((gtLabels a (before b)).map (fun y => (leaf a y).length)).sum +
        (leaf a b).idxOf key) := by
  let row := fun x : Fin n => (gtLabels x (List.finRange n)).flatMap (leaf x)
  have hm : key ∈ row a := List.mem_flatMap.mpr
    ⟨b,List.mem_filter.mpr ⟨List.mem_finRange b,decide_eq_true hab⟩,hmem⟩
  have hfirst : ∀ x ∈ before a, key ∉ row x := by
    intro x hx hk
    obtain ⟨y,_,hky⟩ := List.mem_flatMap.mp hk
    have e := (owners x y hky).1
    subst x
    exact (Fin.lt_irrefl _) (before_lt hx)
  have hsecond : ∀ y ∈ gtLabels a (before b), key ∉ leaf a y := by
    intro y hy hk
    have e := (owners a y hk).2
    subst y
    exact (Fin.lt_irrefl _) (before_lt (List.mem_filter.mp hy).1)
  have hrow (x : Fin n) : (row x).length =
      ((after x).map (fun y => (leaf x y).length)).sum := by
    unfold row
    rw [gt_range,List.length_flatMap]
  change ((List.finRange n).flatMap row).idxOf key = _
  have e1 :
      ((List.finRange n).flatMap row).idxOf key =
        ((before a).map (fun x => (row x).length)).sum + (row a).idxOf key := by
    rw [fin_split a,idxOf_flatMap_block row _ _ a hfirst hm]
  have e2 : (row a).idxOf key =
      ((gtLabels a (before b)).map (fun y => (leaf a y).length)).sum +
        (leaf a b).idxOf key := by
    unfold row
    rw [gt_split hab,idxOf_flatMap_block (leaf a) _ _ b hsecond hmem]
  rw [e1,e2]
  simp only [hrow]

#print axioms idxOf_flatMap_block
#print axioms idxOf_inclusive_map
#print axioms from_pairs
#print axioms from_triples
#print axioms idxOf_ordered2

end ES33.EndpointConcrete.WeightedRank
