import Order17Sources
import Netlist

open Finset
open scoped BigOperators

namespace DegreeFiveOClique

abbrev Arc17 := Fin 17 × Fin 17

/-- The 32 candidate routes for a distinct pair in the raw SAT encoding. -/
def routeOptions (u v : Fin 17) : List (List Arc17) :=
  let mids := (List.finRange 17).filter fun w => w != u && w != v
  [[(u,v)], [(v,u)]] ++ mids.map (fun w => [(u,w), (w,v)]) ++
    mids.map (fun w => [(v,w), (w,u)])

/-- The graph arcs give an assignment satisfying each raw pair-coverage assertion. -/
theorem routeOptions_sat (B : Fin 17 → Fin 17 → Bool) (h : Oclique B)
    {u v : Fin 17} (hne : u ≠ v) :
    ((routeOptions u v).any fun path => path.all fun e => B e.1 e.2) = true := by
  apply List.any_eq_true.mpr
  rcases h.2.2 u v hne with hUV | hVU | ⟨w, huw, hwv⟩ | ⟨w, hvw, hwu⟩
  · refine ⟨[(u,v)], by simp [routeOptions], by simpa using hUV⟩
  · refine ⟨[(v,u)], by simp [routeOptions], by simpa using hVU⟩
  · have hwu : w ≠ u := fun e => by subst w; simp [h.1] at huw
    have hwv' : w ≠ v := fun e => by subst w; simp [h.1] at hwv
    refine ⟨[(u,w),(w,v)], ?_, by simp [huw, hwv]⟩
    have hm : w ∈ (List.finRange 17).filter (fun w => w != u && w != v) := by
      simp [hwu, hwv']
    simp only [routeOptions, List.mem_append]
    exact Or.inl (Or.inr (List.mem_map_of_mem hm))
  · have hwv : w ≠ v := fun e => by subst w; simp [h.1] at hvw
    have hwu' : w ≠ u := fun e => by subst w; simp [h.1] at hwu
    refine ⟨[(v,w),(w,u)], ?_, by simp [hvw, hwu]⟩
    have hm : w ∈ (List.finRange 17).filter (fun w => w != u && w != v) := by
      simp [hwu', hwv]
    simp only [routeOptions, List.mem_append]
    exact Or.inr (List.mem_map_of_mem hm)

theorem noOpposed_sat (B : Fin 17 → Fin 17 → Bool) (h : Oclique B) (u v : Fin 17) :
    !(B u v && B v u) = true := by
  cases hu : B u v
  · simp [hu]
  · simp [hu, h.2.1 u v hu]

/-- The input sequence for one semidegree constraint, in vertex order. -/
def semidegreeBits (f : Fin 17 → Bool) (v : Fin 17) : List Bool :=
  ((List.finRange 17).filter (· != v)).map f

private theorem countP_toFinset {α : Type*} [DecidableEq α] (f : α → Bool)
    (xs : List α) (h : xs.Nodup) :
    (xs.countP f : ℤ) = ∑ x ∈ xs.toFinset, (if f x then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, sum_insert (by simpa using hn)]
    cases he : f x <;> simp [List.countP_cons, he, ih ht, add_comm]

theorem semidegreeBits_count (f : Fin 17 → Bool) (v : Fin 17) (h : f v = false) :
    ((semidegreeBits f v).countP id : ℤ) = ∑ x, (if f x then 1 else 0) := by
  let xs := (List.finRange 17).filter (· != v)
  have hn : xs.Nodup := (List.nodup_finRange 17).filter _
  have hx : xs.toFinset = univ.erase v := by
    ext x
    simp [xs, List.mem_finRange]
  rw [semidegreeBits, List.countP_map]
  change (xs.countP f : ℤ) = _
  rw [countP_toFinset f xs hn, hx, ← sum_erase_add _ _ (mem_univ v)]
  simp [h]

/-- The degree-five vertex constraint has the same incoming/outgoing input
lists as the Python generators. -/
theorem degreeFive_sat (B : Fin 17 → Fin 17 → Bool) (h : Oclique B)
    (v : Fin 17) (hd : outD B v + inD B v = 5) :
    let inputs := semidegreeBits (fun w => B w v) v ++ semidegreeBits (B v) v
    (CaseCNF.reaches inputs 5 && !CaseCNF.reaches inputs 6) = true := by
  dsimp
  rw [CaseCNF.reaches_exact, List.countP_append]
  have hi := semidegreeBits_count (fun w => B w v) v (h.1 v)
  have ho := semidegreeBits_count (B v) v (h.1 v)
  change _ = inD B v at hi
  change _ = outD B v at ho
  omega

#print axioms routeOptions_sat
#print axioms noOpposed_sat
#print axioms degreeFive_sat

end DegreeFiveOClique
