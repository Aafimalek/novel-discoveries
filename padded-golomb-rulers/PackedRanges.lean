import PackedHistogram

namespace Golomb

/-- Positions able to contribute at the respective boundary below cutoff D. -/
def nearLeft (D : Nat) (H : List Nat) := H.filter (fun x => decide (x<D))
def nearRight (M D : Nat) (H : List Nat) := H.filter (fun x => decide (M+1-D≤x))

/-- The test for distance d is identical to the original test, but its two end
lists exclude coordinates incapable of contributing at any tested distance. -/
def packedDistance (M g h A d : Nat) (L R : List Nat) : Bool :=
  decide (M+1 + (A / (h+1)^d % (h+1) +
    L.countP (fun x => decide (x<d)) +
    R.countP (fun x => decide (M+1-d≤x))) ≤ g+d+2*h)

def packedRange (M g h A offset len : Nat) (L R : List Nat) : Bool :=
  (List.range len).all (fun i => packedDistance M g h A (offset+i+1) L R)

theorem packedRange_at (M g h A offset len : Nat) (L R : List Nat)
    (pass : packedRange M g h A offset len L R = true)
    (d : Nat) (lo : offset<d) (hi : d≤offset+len) :
    packedDistance M g h A d L R = true := by
  have test := List.all_eq_true.mp pass (d-(offset+1)) (List.mem_range.mpr (by omega))
  have e : offset+(d-(offset+1))+1=d := by omega
  rwa [e] at test

/-- Partitioning the checked range only affects kernel workloads, not the
certified distance predicate. The short boundary lists are checked once. -/
theorem realizesPackedRanges (M g n D : Nat) (H L R : List Nat) (A : Nat)
    (ordered : H.Pairwise (· < ·)) (inside : H.all (fun x => decide (0<x ∧ x<M)))
    (width : M+1=n+H.length) (beyond : M+1≤g+(D+1))
    (packed : packCounts (H.length+1) (differenceEntries D H) = A)
    (left : nearLeft D H = L) (right : nearRight M D H = R)
    (test : ∀ d, 0<d → d≤D → packedDistance M g H.length A d L R = true) :
    Realizes g n M (certificateWord M H) := by
  apply realizesPacked M g n D H A ordered inside width beyond packed
  unfold packedFitsWith
  rw [List.all_eq_true]
  intro i hi
  have hd : i+1≤D := by have := List.mem_range.mp hi; omega
  have checked := test (i+1) (by omega) hd
  have left_eq : L.countP (fun x => decide (x<i+1)) = H.countP (fun x => decide (x<i+1)) := by
    rw [← left, nearLeft, List.countP_filter]
    apply List.countP_congr
    intro x _
    by_cases hit : x<i+1
    · simp [hit, show x<D by omega]
    · simp [hit]
  have right_eq : R.countP (fun x => decide (M+1-(i+1)≤x)) =
      H.countP (fun x => decide (M+1-(i+1)≤x)) := by
    rw [← right, nearRight, List.countP_filter]
    apply List.countP_congr
    intro x _
    by_cases hit : M+1-(i+1)≤x
    · have small : M+1-D≤x := by omega
      simp only [hit, small, decide_true, Bool.true_and]
    · simp only [hit, decide_false, Bool.false_and]
  unfold packedDistance at checked
  rw [left_eq,right_eq] at checked
  exact checked

#print axioms realizesPackedRanges

end Golomb
