import Order17RouteBits

open Finset

namespace DegreeFiveOClique.Census

def repeatBits (o : BaseOps α) (cap : Nat) (u v : Fin 17) : List α :=
  (List.range cap).map fun i => o.atLeast (i+2) (routeBits o u v)

def repeatList (o : BaseOps α) (cap : Nat) :=
  nonanchorPairs.flatMap fun (u,v) => repeatBits o cap u v

theorem repeatList_rel (B cap) : List.Forall₂ (Agrees B)
    (repeatList rawOps cap) (repeatList (graphOps B) cap) := by
  unfold repeatList
  apply flat_rel
  rintro ⟨u,v⟩
  unfold repeatBits
  apply map_rel
  intro i
  exact ge_rel _ (routeBits_rel B u v)

theorem count_flat_sum {α} [DecidableEq α] (f : α → List Bool) (xs : List α) (hn : xs.Nodup) :
    ((xs.flatMap f).countP id : ℤ) = ∑ i ∈ xs.toFinset, ((f i).countP id : ℤ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,sum_insert (by simpa using hx),List.flatMap_cons,
      List.countP_append,Nat.cast_add,ih ht]

theorem nonanchor_count (f : Fin 17 → Fin 17 → List Bool) :
    ((nonanchorPairs.flatMap fun (u,v) => f u v).countP id : ℤ) =
      pairSum (univ.erase 0) (fun u v => ((f u v).countP id : ℤ)) := by
  have hn : nonanchor.Nodup := (List.nodup_finRange 17).filter _
  have he : nonanchor.toFinset = univ.erase 0 := by ext; simp [nonanchor]
  rw [nonanchorPairs,List.flatMap_assoc,count_flat_sum _ _ hn,he,pairSum]
  apply sum_congr rfl
  intro u _
  rw [List.flatMap_map,count_flat_sum _ _ (hn.filter _)]
  have hf : (nonanchor.filter fun v => decide (u < v)).toFinset =
      (univ.erase 0).filter (fun v => u < v) := by ext; simp [nonanchor,and_comm]
  rw [hf,sum_filter]

theorem count_thresholds (k n : Nat) (hk : 1 ≤ k) (hn : k ≤ n+1) :
    (((List.range n).map fun i => decide (i+2 ≤ k)).countP id : ℤ) = (k : ℤ) - 1 := by
  induction n with
  | zero => have : k = 1 := by omega
            subst k; decide
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.countP_append,Nat.cast_add]
    by_cases he : k ≤ n+1
    · have hfalse : ¬n+2 ≤ k := by omega
      simp [ih he,hfalse] at *
      omega
    · have eq : k = n+2 := by omega
      subst k
      have htrue : ((List.range n).map fun i => decide (i+2 ≤ n+2)) =
          (List.range n).map fun _ => true := by
        apply List.map_congr_left
        intro i hi
        have := List.mem_range.mp hi
        simp [show i ≤ n by omega]
      have rep (m : Nat) : (List.replicate m true).countP id = m := by
        induction m with
        | zero => rfl
        | succ m ih => simp [List.replicate_succ,List.countP_cons,ih]
      rw [htrue]
      simp [rep]
      omega

theorem repeatList_count {B} (h : Oclique B) {cap : Nat}
    (hc : (cap : ℤ) = pairSum (univ.erase 0) (routeSurplus B)) :
    (repeatList (graphOps B) cap).countP id = cap := by
  apply Int.ofNat_inj.mp
  rw [repeatList,nonanchor_count, hc,pairSum,pairSum]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  split
  · next lt =>
      have hle := routeSurplus_le_pairSum B h _ hu hv lt
      have hnn := routeSurplus_nonneg B h u v
      have he := routeBits_count h u v
      simp only [routeSurplus,req,if_neg lt.ne] at hle hnn ⊢
      exact (count_thresholds ((routeBits (graphOps B) u v).countP id) cap
        (by omega) (by omega)).trans (by rw [he])
  · rfl

#print axioms repeatList_count

end DegreeFiveOClique.Census
