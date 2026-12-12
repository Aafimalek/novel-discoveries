import Order17RepeatBits

open Finset

namespace DegreeFiveOClique.Census

def residual (s : Nat) (row : CaseRow) (b : ℤ) : ℤ :=
  6 - ((s : ℤ)-2)^2 - 2*b - ((∑ i, row.degrees i)-12)

theorem residual_exact {B s row sorted} (h : Oclique B) (hs : s = 1 ∨ s = 2) (p : PinnedRow B s row sorted)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    residual s row (rowFlags row + exteriorFlags B) = pairSum (univ.erase 0) (routeSurplus B) ∧
    residual s row (rowFlags row + exteriorFlags B) = repeatCap B s ∧
    0 ≤ residual s row (rowFlags row + exteriorFlags B) ∧
    2 * exteriorFlags B ≤ residual s row (rowFlags row) := by
  have he := (row_budget h hs p hd).2
  have hn : 0 ≤ pairSum (univ.erase 0) (routeSurplus B) := by
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
    split
    · exact routeSurplus_nonneg B h _ _
    · exact le_rfl
  rw [he] at hn
  have ho := (p.anchor_degrees hs).1
  refine ⟨he.symm,?_,hn,?_⟩
  · simp only [residual,repeatCap,ho,row_flags_exact p hd,p.directions]
  · unfold residual
    omega

def tightPair (o : BaseOps α) (cap : ℤ) (u v : Fin 17) :=
  basePair o u v ++ if u = 0 then [] else [o.atMost (1+cap).toNat (routeBits o u v)]

def tight (o : BaseOps α) (s : Nat) (row : CaseRow) (sorted : Bool) :=
  let cap := residual s row (rowFlags row)
  PairCNF.pairs.flatMap (fun (i,j) => tightPair o cap i j) ++
  (List.finRange 4).flatMap (nearAssertions o s row) ++
  (List.finRange 12).flatMap (farAssertions o) ++
  ((List.finRange 17).filter (· != 0)).flatMap (anchorPins o s) ++
  [o.atMost (cap / 2).toNat (List.ofFn o.flag)] ++
  (List.finRange 4).flatMap (insidePins o row) ++
  (List.finRange 12).flatMap (columnPins o s row sorted)

theorem tight_true {B s row sorted} (h : Oclique B) (hs : s = 1 ∨ s = 2) (p : PinnedRow B s row sorted)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    ∀ x ∈ tight (graphOps B) s row sorted, x = true := by
  intro x hx
  have base := baseAssertions_true h hs p hd x
  simp only [tight,baseAssertions,List.mem_append,List.mem_singleton] at hx base
  obtain ⟨he,_,_,hb⟩ := residual_exact h hs p hd
  have flags : ((List.ofFn (graphOps B).flag).countP id : ℤ) = exteriorFlags B := flag_count _
  rcases hx with (((((hx | hn) | hf) | ha) | hc) | hi) | hm
  · obtain ⟨⟨u,v⟩,huv,hx⟩ := List.mem_flatMap.mp hx
    simp only [tightPair,List.mem_append] at hx
    rcases hx with hx | hx
    · exact base (.inl (.inl (.inl (.inl (.inl (.inl (List.mem_flatMap.mpr ⟨(u,v),huv,hx⟩)))))))
    split at hx
    · contradiction
    next hu =>
      have lt : u < v := by simpa [PairCNF.pairs,PairCNF.vertex] using huv
      have hv : v ≠ 0 := by omega
      have hm : (u,v) ∈ nonanchorPairs := by simp [nonanchorPairs,nonanchor,hu,hv,lt]
      have hp := pair_bound h hm
      rw [←he] at hp
      rw [List.mem_singleton.mp hx]
      change decide (_ ≤ _) = true
      rw [decide_eq_true_eq]
      unfold residual at hp ⊢
      omega
  · exact base (.inl (.inl (.inl (.inl (.inl (.inr hn))))))
  · exact base (.inl (.inl (.inl (.inl (.inr hf)))))
  · exact base (.inl (.inl (.inl (.inr ha))))
  · rw [hc]
    change decide (_ ≤ _) = true
    rw [decide_eq_true_eq]
    omega
  · exact base (.inl (.inr hi))
  · exact base (.inr hm)

set_option maxHeartbeats 1000000 in
theorem tight_rel (B s row sorted) : List.Forall₂ (Agrees B)
    (tight rawOps s row sorted) (tight (graphOps B) s row sorted) := by
  unfold tight
  refine append_rel (append_rel (append_rel (append_rel (append_rel (append_rel ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · apply flat_rel
    rintro ⟨i,j⟩
    unfold tightPair basePair routeBits
    by_cases e : i = 0 <;> simp only [e,if_true,if_false] <;> relateBaseOps
  · apply flat_rel
    intro i
    unfold nearAssertions totalFive inList outList
    by_cases h : (anchorNeighbor i).val ≤ s <;> simp only [h,if_true,if_false] <;> relateBaseOps
  · apply flat_rel
    intro j
    unfold farAssertions totalFive inList outList
    relateBaseOps
  · apply flat_rel
    intro v
    unfold anchorPins
    relateBaseOps
  · relateBaseOps
  · apply flat_rel
    intro i
    unfold insidePins
    relateBaseOps
  · apply flat_rel
    intro j
    unfold columnPins
    apply append_rel
    · apply map_rel
      intro i
      by_cases h : (anchorNeighbor i).val ≤ s <;> simp only [h,if_true,if_false] <;> relateBaseOps
    · by_cases hj : j.val > 0
      · simp only [hj,dif_pos,if_true]
        by_cases same : sorted = true ∧ maskAt row ⟨j.val-1, by omega⟩ = maskAt row j <;>
          simp only [same,true_and,if_true,if_false,outList] <;> relateBaseOps
      · simp only [hj,dif_neg,if_false]
        exact .nil

#print axioms tight_true

end DegreeFiveOClique.Census
