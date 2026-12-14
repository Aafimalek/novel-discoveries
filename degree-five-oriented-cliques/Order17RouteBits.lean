import Order17DegreeSignals

open Finset

namespace DegreeFiveOClique.Census

def routeBits (o : BaseOps α) (u v : Fin 17) :=
  (routeOptions u v).map fun path => o.all (path.map fun (x,y) => o.arc x y)

theorem routeBits_rel (B u v) : List.Forall₂ (Agrees B)
    (routeBits rawOps u v) (routeBits (graphOps B) u v) := by
  unfold routeBits
  relateBaseOps

theorem count_filtered {α} (p : α → Bool) (f : α → Bool) (xs : List α) :
    (((xs.filter p).map f).countP id : ℤ) =
      (xs.map fun x => if p x && f x then (1 : ℤ) else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hf : f x <;>
      simp [hp,hf,List.countP_cons,add_comm] at ih ⊢ <;> omega

private theorem count_middles {B} (h : Oclique B) (u v : Fin 17) (p : Fin 17 → Bool)
    (hp : ∀ w, p w = true ↔ w ≠ u ∧ w ≠ v) :
    ((((List.finRange 17).filter p).map fun w => B u w && B w v).countP id : ℤ) =
      ∑ w, a B u w * a B w v := by
  rw [count_filtered,←List.ofFn_eq_map,Fin.sum_ofFn]
  apply sum_congr rfl
  intro w _
  by_cases hu : w = u
  · subst w; simp [a,h.1]
  by_cases hv : w = v
  · subst w; simp [a,h.1]
  have he := (hp w).mpr ⟨hu,hv⟩
  cases h1 : B u w <;> cases h2 : B w v <;> simp [a,h1,h2,he]

theorem routeBits_count {B} (h : Oclique B) (u v : Fin 17) :
    ((routeBits (graphOps B) u v).countP id : ℤ) = r B u v := by
  let p := fun w => w != u && w != v
  have h1 := count_middles h u v p (by intro w; simp [p])
  have h2 := count_middles h v u p (by intro w; simp [p,and_comm])
  simp only [routeBits,routeOptions,List.map_append,List.map_map,Function.comp_def,
    List.map_cons,List.map_nil,graphOps,List.all_cons,List.all_nil,id_eq,Bool.and_true,
    List.countP_append,Nat.cast_add]
  rw [h1,h2,r,sum_add_distrib]
  simp only [List.countP_cons,List.countP_nil,id_eq,a]
  cases B u v <;> cases B v u <;> simp <;> ring

def nonanchor := (List.finRange 17).filter (· != 0)

def nonanchorPairs := nonanchor.flatMap fun u =>
  (nonanchor.filter fun v => u < v).map fun v => (u,v)

theorem nonanchorPairs_mem {u v} (hm : (u,v) ∈ nonanchorPairs) :
    u ≠ 0 ∧ v ≠ 0 ∧ u < v := by
  simp [nonanchorPairs,nonanchor,List.mem_finRange,and_assoc] at hm
  exact ⟨hm.1,hm.2.2,hm.2.1⟩

theorem pair_bound {B} (h : Oclique B) {u v} (hm : (u,v) ∈ nonanchorPairs) :
    ((routeBits (graphOps B) u v).countP id : ℤ) ≤ 1 + pairSum (univ.erase 0) (routeSurplus B) := by
  obtain ⟨hu,hv,lt⟩ := nonanchorPairs_mem hm
  have hh := routeSurplus_le_pairSum B h (univ.erase 0) (by simp [hu] : u ∈ _)
    (by simp [hv] : v ∈ _) lt
  rw [routeBits_count h]
  simp only [routeSurplus,req,if_neg lt.ne] at hh
  omega

#print axioms pair_bound

end DegreeFiveOClique.Census
