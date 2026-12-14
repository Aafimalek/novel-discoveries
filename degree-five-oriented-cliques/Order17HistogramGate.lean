import Order17DegreeSignals
import Order17Plans

open Finset

namespace DegreeFiveOClique.Census

def graphHistogram (B : Fin 17 → Fin 17 → Bool) : Histogram :=
  (hist B 1,hist B 2,hist B 3,hist B 4)

def bucket (o : BaseOps α) (d : Tests α) (k : Nat) (n : ℤ) :=
  o.exactly n.toNat (List.ofFn fun j => d true false (outsideLabel j) k)

def histogramGate (o : BaseOps α) (d : Tests α) (choices : List Histogram) :=
  o.any (choices.map fun c => o.all [
    bucket o d 1 c.1, bucket o d 2 c.2.1, bucket o d 3 c.2.2.1, bucket o d 4 c.2.2.2])

theorem histogramGate_rel (B choices) : Agrees B (histogramGate rawOps rawTests choices)
    (histogramGate (graphOps B) (degreeTest B) choices) := by
  unfold histogramGate bucket
  relateBaseOps <;> exact test_rel _ _ _ _ _

private theorem bucket_count {n} (f : Fin n → ℤ) (k : ℤ) :
    ((List.ofFn fun j => decide (f j = k)).countP id : ℤ) =
      ∑ j, if f j = k then (1 : ℤ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.countP_cons,Fin.sum_univ_succ]
    have ht := ih (fun i => f i.succ)
    by_cases he : f 0 = k <;>
      simp only [he,decide_true,decide_false,id_eq,ite_true,ite_false,if_true,if_false,
        Bool.false_eq_true,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,zero_add] at * <;> omega

theorem bucket_true (B) (k : Nat) :
    bucket (graphOps B) (degreeTest B) k (hist B k) = true := by
  change decide (((List.ofFn fun j => decide (outD B (outsideLabel j) = (k : ℤ))).countP id) =
    (hist B k).toNat) = true
  have hh := bucket_count (fun j => outD B (outsideLabel j)) (k : ℤ)
  rw [decide_eq_true_eq,hist,←hh,Int.toNat_natCast]

theorem histogramGate_true {B choices} (hc : graphHistogram B ∈ choices) :
    histogramGate (graphOps B) (degreeTest B) choices = true := by
  unfold histogramGate
  apply List.any_eq_true.mpr
  refine ⟨_,List.mem_map.mpr ⟨graphHistogram B,hc,rfl⟩,?_⟩
  have h1 := bucket_true B 1
  have h2 := bucket_true B 2
  have h3 := bucket_true B 3
  have h4 := bucket_true B 4
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h1 h2 h3 h4
  simp only [graphHistogram,h1,h2,h3,h4]
  rfl

#print axioms histogramGate_true

end DegreeFiveOClique.Census
