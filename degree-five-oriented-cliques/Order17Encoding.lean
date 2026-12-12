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

/-- Nondecreasing outdegree implies the raw threshold implications
inserted between equal-mask exterior vertices. -/
theorem outdegreeThreshold_sat (B : Fin 17 → Fin 17 → Bool) (h : Oclique B)
    {u v : Fin 17} (hdeg : outD B u ≤ outD B v) (threshold : Nat) :
    (!CaseCNF.reaches (semidegreeBits (B u) u) threshold ||
      CaseCNF.reaches (semidegreeBits (B v) v) threshold) = true := by
  cases hu : CaseCNF.reaches (semidegreeBits (B u) u) threshold
  · simp [hu]
  · simp only [hu, Bool.not_true, Bool.false_or]
    rw [CaseCNF.reaches_correct] at hu ⊢
    have hu' := semidegreeBits_count (B u) u (h.1 u)
    have hv' := semidegreeBits_count (B v) v (h.1 v)
    change _ = outD B u at hu'
    change _ = outD B v at hv'
    omega

/-- Labels 1–4, expressed as a function of the four continuation bits. -/
def anchorNeighbor (bit : Fin 4) : Fin 17 :=
  ⟨bit.val + 1, by omega⟩

def continuationBit (B : Fin 17 → Fin 17 → Bool) (side : Nat)
    (v : Fin 17) (bit : Fin 4) : Bool :=
  if (anchorNeighbor bit).val ≤ side then B (anchorNeighbor bit) v else B v (anchorNeighbor bit)

/-- For a graph with the anchor pins, the mask of every exterior vertex
has a set bit. The witness is a middle vertex on a route to the anchor. -/
theorem anchorMask_nonempty (B : Fin 17 → Fin 17 → Bool) (h : Oclique B)
    {side : Nat} (hs : side ≤ 4)
    (hOut : ∀ x, B 0 x = decide (0 < x.val ∧ x.val ≤ side))
    (hIn : ∀ x, B x 0 = decide (side < x.val ∧ x.val ≤ 4))
    {v : Fin 17} (hv : 5 ≤ v.val) :
    ∃ bit, continuationBit B side v bit = true := by
  have hne : (0 : Fin 17) ≠ v := by
    intro e
    subst v
    simp at hv
  rcases h.2.2 0 v hne with ho | hi | ⟨x,h0x,hxv⟩ | ⟨x,hvx,hx0⟩
  · rw [hOut] at ho
    have := (of_decide_eq_true ho).2
    omega
  · rw [hIn] at hi
    have := (of_decide_eq_true hi).2
    omega
  · have hx := of_decide_eq_true ((hOut x).symm.trans h0x)
    let bit : Fin 4 := ⟨x.val - 1, by omega⟩
    have hb : anchorNeighbor bit = x := by
      apply Fin.ext
      change x.val - 1 + 1 = x.val
      omega
    exact ⟨bit, by simp [continuationBit, hb, hx.2, hxv]⟩
  · have hx := of_decide_eq_true ((hIn x).symm.trans hx0)
    let bit : Fin 4 := ⟨x.val - 1, by omega⟩
    have hb : anchorNeighbor bit = x := by
      apply Fin.ext
      change x.val - 1 + 1 = x.val
      omega
    exact ⟨bit, by simp [continuationBit, hb, Nat.not_le.mpr hx.1, hvx]⟩

#print axioms routeOptions_sat
#print axioms noOpposed_sat
#print axioms degreeFive_sat
#print axioms outdegreeThreshold_sat
#print axioms anchorMask_nonempty

end DegreeFiveOClique
