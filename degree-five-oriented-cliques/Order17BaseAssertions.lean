import Order17RowBudget
import Order17PairCNF

open Finset
open scoped BigOperators

namespace DegreeFiveOClique.Census

/-- Operations in the source language of the numbered base formulas. -/
structure BaseOps (α : Type) where
  arc : Fin 17 → Fin 17 → α
  flag : Fin 12 → α
  neg : α → α
  any : List α → α
  all : List α → α
  bothEqual : α → α → α
  implies : α → α → α
  atLeast : Nat → List α → α
  atMost : Nat → List α → α
  exactly : Nat → List α → α

def basePair (o : BaseOps α) (i j : Fin 17) := [
  o.neg (o.all [o.arc i j, o.arc j i]),
  o.any ((routeOptions i j).map fun path => o.all (path.map fun (x,y) => o.arc x y))]

def outList (o : BaseOps α) (v : Fin 17) :=
  ((List.finRange 17).filter (· != v)).map (o.arc v)
def inList (o : BaseOps α) (v : Fin 17) :=
  ((List.finRange 17).filter (· != v)).map (fun w => o.arc w v)
def totalFive (o : BaseOps α) (v : Fin 17) := o.exactly 5 (inList o v ++ outList o v)

def nearAssertions (o : BaseOps α) (s : Nat) (r : CaseRow) (i : Fin 4) :=
  let v := anchorNeighbor i
  [totalFive o v,o.exactly (r.degrees i).toNat (if v.val ≤ s then outList o v else inList o v)]

def farAssertions (o : BaseOps α) (j : Fin 12) :=
  let v := outsideLabel j
  let xs := outList o v
  [totalFive o v,o.atLeast 1 xs,o.atMost 4 xs,o.bothEqual (o.flag j) (o.any [o.exactly 1 xs,o.exactly 4 xs])]

def pin (o : BaseOps α) (x : α) (b : Bool) := if b then x else o.neg x

def anchorPins (o : BaseOps α) (s : Nat) (v : Fin 17) :=
  [pin o (o.arc 0 v) (decide (v.val ≤ s)),pin o (o.arc v 0) (decide (s < v.val ∧ v.val ≤ 4))]

def insidePins (o : BaseOps α) (r : CaseRow) (i : Fin 4) :=
  ((List.finRange 4).filter (· != i)).map fun j =>
    pin o (o.arc (anchorNeighbor i) (anchorNeighbor j)) (decide ((i,j) ∈ r.edges))

def maskAt (r : CaseRow) (j : Fin 12) := r.masks[j.val]?.getD 0

def columnPins (o : BaseOps α) (s : Nat) (r : CaseRow) (sorted : Bool) (j : Fin 12) :=
  let v := outsideLabel j
  let pins := (List.finRange 4).map fun i =>
    let u := anchorNeighbor i
    pin o (if u.val ≤ s then o.arc u v else o.arc v u) ((maskAt r j).testBit i.val)
  pins ++ (if j.val > 0 then
    let prev : Fin 12 := ⟨j.val-1, by omega⟩
    if sorted = true ∧ maskAt r prev = maskAt r j then
      [2,3,4].map fun k => o.implies (o.atLeast k (outList o (outsideLabel prev))) (o.atLeast k (outList o v))
    else [] else [])

def baseAssertions (o : BaseOps α) (s : Nat) (r : CaseRow) (sorted : Bool := true) :=
  PairCNF.pairs.flatMap (fun (i,j) => basePair o i j) ++
  (List.finRange 4).flatMap (nearAssertions o s r) ++
  (List.finRange 12).flatMap (farAssertions o) ++
  ((List.finRange 17).filter (· != 0)).flatMap (anchorPins o s) ++
  [o.atMost (3 - (if s = 1 then 1 else 0) - rowFlags r).toNat (List.ofFn o.flag)] ++
  (List.finRange 4).flatMap (insidePins o r) ++
  (List.finRange 12).flatMap (columnPins o s r sorted)

def graphOps (B : Fin 17 → Fin 17 → Bool) : BaseOps Bool where
  arc := B
  flag := fun j => decide (outD B (outsideLabel j) = 1 ∨ outD B (outsideLabel j) = 4)
  neg := (!·)
  any := (·.any id)
  all := (·.all id)
  bothEqual := (· == ·)
  implies := fun x y => !x || y
  atLeast := fun k xs => decide (k ≤ xs.countP id)
  atMost := fun k xs => decide (xs.countP id ≤ k)
  exactly := fun k xs => decide (xs.countP id = k)

theorem flag_count {n} (f : Fin n → ℤ) :
    ((List.ofFn fun j => decide (f j = 1 ∨ f j = 4)).countP id : ℤ) = ∑ j, extreme (f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.countP_cons,Fin.sum_univ_succ]
    have ht := ih (fun i => f i.succ)
    by_cases he : f 0 = 1 ∨ f 0 = 4 <;>
      simp only [he,decide_true,decide_false,id_eq,ite_true,ite_false,extreme,if_true,if_false,
        Bool.false_eq_true,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,zero_add] at * <;> omega

private theorem pin_true (B : Fin 17 → Fin 17 → Bool) (b : Bool) : pin (graphOps B) b b = true := by
  cases b <;> rfl

theorem baseAssertions_true {B s row sorted} (h : Oclique B) (hs : s = 1 ∨ s = 2) (p : PinnedRow B s row sorted)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    ∀ x ∈ baseAssertions (graphOps B) s row sorted, x = true := by
  let o := graphOps B
  have outc (v) : ((outList o v).countP id : ℤ) = outD B v :=
    semidegreeBits_count (B v) v (h.1 v)
  have inc (v) : ((inList o v).countP id : ℤ) = inD B v :=
    semidegreeBits_count (fun w => B w v) v (h.1 v)
  obtain ⟨ho,hi⟩ := p.anchor_degrees hs
  have hmax (v) : outD B v + inD B v ≤ 5 := by
    by_cases hv : v = 0
    · subst v; omega
    · rw [hd _ hv]
  have total (v) (hv : v ≠ 0) : totalFive o v = true := by
    change decide ((inList o v ++ outList o v).countP id = 5) = true
    rw [decide_eq_true_eq,List.countP_append]
    have := hd v hv
    have := inc v
    have := outc v
    omega
  have mask (j : Fin 12) : maskAt row j = maskCode B s (outsideLabel j) := by
    rw [maskAt,←p.masks,List.getElem?_ofFn]
    simp [j.isLt]
  intro x hx
  simp only [baseAssertions,List.mem_append,List.mem_flatMap,List.mem_singleton] at hx
  rcases hx with (((((⟨⟨i,j⟩,hpair,hx⟩ | ⟨i,_,hx⟩) | ⟨j,_,hx⟩) | ⟨v,hv,hx⟩) | hx) | ⟨i,_,hx⟩) | ⟨j,_,hx⟩
  · obtain ⟨i',_,he⟩ := List.mem_flatMap.mp hpair
    obtain ⟨v,hv,heq⟩ := List.mem_map.mp he
    cases heq
    have hne : i ≠ j := (of_decide_eq_true (List.mem_filter.mp hv).2 : i < j).ne
    simp only [basePair,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · simpa [graphOps] using noOpposed_sat B h i j
    · simpa [graphOps,List.any_map,List.all_map,Function.comp_def] using routeOptions_sat B h hne
  · have hn : anchorNeighbor i ≠ 0 := by intro he; have := congrArg Fin.val he; change i.val+1=0 at this; omega
    simp only [nearAssertions,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact total _ hn
    · have hh := p.directions i
      unfold continuationDegree at hh
      change decide (((if (anchorNeighbor i).val ≤ s then outList o _ else inList o _)).countP id = _) = true
      rw [decide_eq_true_eq]
      have ofact := outc (anchorNeighbor i)
      have ifact := inc (anchorNeighbor i)
      by_cases he : (anchorNeighbor i).val ≤ s <;> simp only [he,if_true,if_false] at hh ⊢ <;> omega
  · have hn : outsideLabel j ≠ 0 := by intro he; have := congrArg Fin.val he; change j.val+5=0 at this; omega
    have he := hd _ hn
    have hp := order17_positive_out B h (by simp) hmax (outsideLabel j)
    have hq := order17_positive_in B h (by simp) hmax (outsideLabel j)
    have oc := outc (outsideLabel j)
    simp only [farAssertions,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact total _ hn
    · change decide (1 ≤ (outList o _).countP id) = true
      rw [decide_eq_true_eq]; omega
    · change decide ((outList o _).countP id ≤ 4) = true
      rw [decide_eq_true_eq]; omega
    · change (decide (_ ∨ _) == ([decide ((outList o _).countP id = 1),decide ((outList o _).countP id = 4)] : List Bool).any id) = true
      apply beq_iff_eq.mpr
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_cons,List.any_nil,id_eq,Bool.or_false,Bool.or_eq_true,decide_eq_true_eq]
      omega
  · have hn : v ≠ 0 := by simpa using (List.mem_filter.mp hv).2
    have hz : 0 < v.val := by have h := Fin.pos_iff_ne_zero.mpr hn; exact h
    simp only [anchorPins,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> simp only [graphOps,p.anchorOut,p.anchorIn,hz,true_and] <;> exact pin_true B _
  · subst x
    change decide ((List.ofFn (graphOps B).flag).countP id ≤ _) = true
    rw [decide_eq_true_eq]
    have hb := (row_budget h hs p hd).1
    have he : ((List.ofFn (graphOps B).flag).countP id : ℤ) = exteriorFlags B := flag_count _
    omega
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have hn : i ≠ j := Ne.symm (by simpa using (List.mem_filter.mp hj).2)
    change pin (graphOps B) (B (anchorNeighbor i) (anchorNeighbor j)) _ = true
    rw [p.arcs i j hn]; exact pin_true B _
  · change x ∈ columnPins o s row sorted j at hx
    simp only [columnPins,List.mem_append] at hx
    rcases hx with hm | ht
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      change pin o (continuationBit B s (outsideLabel j) i) _ = true
      rw [mask,maskCode_testBit]; exact pin_true B _
    · split at ht <;> try contradiction
      split at ht <;> try contradiction
      rename_i heq
      obtain ⟨hsort,heq⟩ := heq
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
      rw [mask,mask] at heq
      have hb := p.ties hsort _ _ (by change j.val-1 ≤ j.val; omega) heq
      have hc := outc (outsideLabel (⟨j.val-1, by omega⟩ : Fin 12))
      have hc' := outc (outsideLabel j)
      change (!decide (k ≤ (outList o _).countP id) || decide (k ≤ (outList o _).countP id)) = true
      simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      omega

#print axioms baseAssertions_true

end DegreeFiveOClique.Census
