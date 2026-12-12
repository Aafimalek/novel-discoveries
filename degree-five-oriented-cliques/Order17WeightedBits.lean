import Order17SpecialWeight
import Order17RepeatBits

open CaseCNF.RawCircuit
open Finset

namespace DegreeFiveOClique.Census

abbrev Extras (α : Type) := Fin 17 → Fin 17 → Nat → α

def rawExtra : Extras (Signal Input) :=
  fun u v k => CaseCNF.RawCircuit.recall (Input.extra u v k)

def graphExtra (B : Fin 17 → Fin 17 → Bool) : Extras Bool :=
  fun u v k => decide ((k : ℤ) ≤ r B u v)

def defineExtra (u v : Fin 17) (i : Nat) :=
  remember (Input.extra u v (i+2)) (rawOps.atLeast (i+2) (routeBits rawOps u v))

def extraDefinitions := nonanchorPairs.flatMap fun (u,v) =>
  (List.range 3).map (defineExtra u v)

theorem extra_rel (B u v k) : Agrees B (rawExtra u v k) (graphExtra B u v k) :=
  recall_correct (g := graphInput B) (v := graphExtra B u v k)
    (key := Input.extra u v k) (fun _ => rfl)

theorem defineExtra_rel {B} (h : Oclique B) (u v i) : Agrees B (defineExtra u v i) true := by
  apply remember_correct (g := graphInput B) (v := graphExtra B u v (i+2))
    (key := Input.extra u v (i+2)) (fun _ => rfl)
  have he : graphExtra B u v (i+2) =
      (graphOps B).atLeast (i+2) (routeBits (graphOps B) u v) := by
    unfold graphExtra
    rw [←routeBits_count h]
    apply Bool.eq_iff_iff.mpr
    simp only [graphOps,decide_eq_true_eq]
    omega
  rw [he]
  exact ge_rel _ (routeBits_rel B u v)

def weightedBits (o : BaseOps α) (d : Tests α) (extras : Extras α)
    (u v : Fin 17) (i : Nat) :=
  let z := extras u v (i+2)
  (if u = 1 then [z,z] else [o.all [d true false u 3,z]]) ++ [o.all [d true false v 3,z]]

def weightedPair (o : BaseOps α) (d : Tests α) (extras : Extras α) (u v : Fin 17) :=
  (List.range 3).flatMap (weightedBits o d extras u v)

def weightedAssertion (o : BaseOps α) (d : Tests α) (extras : Extras α) :=
  o.exactly 6 (nonanchorPairs.flatMap fun (u,v) => weightedPair o d extras u v)

theorem weighted_rel (B) : Agrees B (weightedAssertion rawOps rawTests rawExtra)
    (weightedAssertion (graphOps B) (degreeTest B) (graphExtra B)) := by
  apply exact_rel
  apply flat_rel
  rintro ⟨u,v⟩
  unfold weightedPair
  apply flat_rel
  intro i
  unfold weightedBits
  by_cases hu : u = 1 <;> simp only [hu,if_true,if_false] <;> relateBaseOps <;>
    first | exact test_rel _ _ _ _ _ | exact extra_rel _ _ _ _

private theorem bit_weight (B u v i) (hv : v ≠ 1) :
    ((weightedBits (graphOps B) (degreeTest B) (graphExtra B) u v i).countP id : ℤ) =
      if graphExtra B u v (i+2) then bonus B u + bonus B v else 0 := by
  by_cases hu : u = 1 <;> by_cases h1 : outD B u = 3 <;> by_cases h2 : outD B v = 3 <;>
    cases hb : graphExtra B u v (i+2) <;>
    simp only [weightedBits,hb] <;>
    simp [degreeTest,graphOps,hu,hv,h1,h2,bonus,List.countP_cons]

private theorem weighted_count (B u v) (hv : v ≠ 1) (xs : List Nat) :
    ((xs.flatMap (weightedBits (graphOps B) (degreeTest B) (graphExtra B) u v)).countP id : ℤ) =
      (bonus B u + bonus B v) * ((xs.map fun i => graphExtra B u v (i+2)).countP id : ℤ) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.countP_append,Nat.cast_add,bit_weight _ _ _ _ hv,ih,
      List.map_cons,List.countP_cons]
    cases hb : graphExtra B u v (i+2) <;> simp
    ring

theorem weighted_true {B row} (h : Oclique B) (p : PinnedRow B 1 row false)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5)
    (hr : (table 1)[16]? = some row) (hf : (1 : ℤ) = rowFlags row + exteriorFlags B) :
    weightedAssertion (graphOps B) (degreeTest B) (graphExtra B) = true := by
  obtain ⟨hw,ht⟩ := special_weight h p hd hr hf
  change decide (_ = 6) = true
  rw [decide_eq_true_eq]
  apply Int.ofNat_inj.mp
  rw [nonanchor_count]
  norm_num only [Nat.cast_ofNat]
  rw [←hw,pairSum,pairSum]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  split
  · next lt =>
      have hu' := ne_of_mem_erase hu
      have hv' : v ≠ 1 := by omega
      have hle := routeSurplus_le_pairSum B h _ hu hv lt
      have hnn := routeSurplus_nonneg B h u v
      have he := routeBits_count h u v
      simp only [routeSurplus,req,if_neg lt.ne] at hle hnn ⊢
      rw [weightedPair,weighted_count _ _ _ hv']
      congr 1
      have heq (i : Nat) : graphExtra B u v (i+2) =
          decide (i+2 ≤ (routeBits (graphOps B) u v).countP id) := by
        unfold graphExtra
        rw [←he]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        omega
      simp only [heq]
      rw [count_thresholds _ _ (by omega) (by omega),he]
  · rfl

#print axioms weighted_true

end DegreeFiveOClique.Census
