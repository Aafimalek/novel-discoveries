import SparseCore

namespace Golomb

/-- The prefix of the distances from x that do not exceed the cutoff.
The coordinate list is sorted, so we stop at the first larger distance. -/
def fromDistances (x D : Nat) : List Nat → List Nat
  | [] => []
  | y::ys => if y ≤ x+D then (y-x)::fromDistances x D ys else []

def differenceEntries (D : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => fromDistances x D xs ++ differenceEntries D xs

private theorem count_fromDistances (x D d : Nat) (ys : List Nat)
    (ordered : ys.Pairwise (· < ·)) (later : ∀ y∈ys, x<y)
    (leD : d≤D) :
    (fromDistances x D ys).count d = ys.count (x+d) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hy,hys⟩ := List.pairwise_cons.mp ordered
    have xy := later y (by simp)
    have rr := ih hys (fun z hz => later z (by simp [hz]))
    by_cases close : y≤x+D
    · simp only [fromDistances, ite_eq_left close, List.count_cons, rr, beq_iff_eq]
      have e : y-x=d ↔ y=x+d := by omega
      simp [e]
    · have n : x+d ∉ y::ys := by
        simp only [List.mem_cons, not_or]
        refine ⟨by omega,?_⟩
        intro mem
        have := hy _ mem
        omega
      rw [List.count_eq_zero.mpr n]
      simp [fromDistances, close]

theorem count_differenceEntries (D d : Nat) (H : List Nat)
    (ordered : H.Pairwise (· < ·)) (pos : 0<d) (leD : d≤D) :
    (differenceEntries D H).count d = H.countP (fun x => H.contains (x+d)) := by
  induction H with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨later,sorted⟩ := List.pairwise_cons.mp ordered
    rw [differenceEntries, List.count_append, count_fromDistances x D d xs sorted later leD,
      ih sorted, List.countP_cons]
    have base : xs.Nodup := sorted.imp (fun h => Nat.ne_of_lt h)
    rw [base.count]
    have rest : xs.countP (fun a => (x::xs).contains (a+d)) =
        xs.countP (fun a => xs.contains (a+d)) := by
      apply List.countP_congr
      intro a ha
      have lt := later a ha
      have ne : a+d ≠ x := by omega
      simp [ne]
    have head : ((x::xs).contains (x+d)) = xs.contains (x+d) := by
      have ne : x+d ≠ x := by omega
      simp [Nat.ne_of_gt pos]
    rw [head,rest]
    simp [Nat.add_comm]

def bump (acc : Array Nat) (d : Nat) : Array Nat :=
  acc.setIfInBounds d ((acc[d]?).getD 0 + 1)

def histogram (D : Nat) (entries : List Nat) : Array Nat :=
  entries.foldl bump (Array.replicate (D+1) 0)

private theorem size_bump (a : Array Nat) (i : Nat) : (bump a i).size=a.size := by
  simp [bump]

private theorem size_fold_bump (entries : List Nat) (a : Array Nat) :
    (entries.foldl bump a).size = a.size := by
  induction entries generalizing a with
  | nil => rfl
  | cons i is ih => simp [List.foldl_cons, ih,size_bump]

private theorem get_fold_bump (entries : List Nat) (a : Array Nat) (d : Nat) (hd : d < a.size) :
    (entries.foldl bump a)[d]? = some (a[d]+entries.count d) := by
  induction entries generalizing a with
  | nil => simp
  | cons i is ih =>
    have bound : d < (bump a i).size := by rwa [size_bump]
    rw [List.foldl_cons, ih _ bound, List.count_cons]
    rw [show (bump a i)[d] = if i=d then (a[i]?).getD 0+1 else a[d] from
       Array.getElem_setIfInBounds hd]
    by_cases h : i=d
    · subst i
      simp [Array.getElem?_eq_getElem hd, Nat.add_comm, Nat.add_assoc]
    · simp [h]

theorem histogram_count (D d : Nat) (entries : List Nat) (hd : d≤D) :
    (histogram D entries)[d]? = some (entries.count d) := by
  rw [histogram, get_fold_bump entries _ _ (by simp; omega)]
  simp

def sparsePairCounter (D : Nat) (H : List Nat) := histogram D (differenceEntries D H)

theorem sparsePairCounter_sound (M D d : Nat) (H : List Nat)
    (sorted : H.Pairwise (· < ·)) (inside : ∀ x ∈ H, x < M+1)
    (pos : 0<d) (limit : d≤D) :
    ((sparsePairCounter D H)[d]?).getD 0 = pairs false d (certificateWord M H) := by
  rw [sparsePairCounter, histogram_count D d _ limit,
    count_differenceEntries D d H sorted pos limit,
    sparse_pairs M d H (sorted.imp (fun h => Nat.ne_of_lt h)) inside]
  rfl

#print axioms sparsePairCounter_sound

/-- Executable certificate: array of sparse pair counts and exact end counts.
No distance larger than the cutoff is examined. -/
def sparseFitsWith (M g D : Nat) (H : List Nat) (A : Array Nat) : Bool :=
  (List.range D).all fun i =>
    let d := i+1
    decide (M+1 + ((A[d]?).getD 0 +
      H.countP (fun x => decide (x<d)) +
      H.countP (fun x => decide (M+1-d≤x))) ≤ g+d+2*H.length)

def sparseFits (M g D : Nat) (H : List Nat) : Bool :=
  sparseFitsWith M g D H (sparsePairCounter D H)

theorem sparseFits_sound (M g D : Nat) (H : List Nat)
    (ordered : H.Pairwise (· < ·)) (inside : ∀ x ∈ H, x < M+1)
    (beyond : M+1 ≤ g+(D+1)) (fits : sparseFits M g D H = true) :
    Admissible g (certificateWord M H) := by
  have hn : H.Nodup := ordered.imp (fun h => Nat.ne_of_lt h)
  apply sparse_admissible M g D H hn inside beyond
  intro d hd hD _
  unfold sparseFits sparseFitsWith at fits
  rw [List.all_eq_true] at fits
  have h := fits (d-1) (List.mem_range.mpr (by omega))
  simp only [show d-1+1=d by omega, decide_eq_true_eq] at h
  rw [sparsePairCounter_sound M D d H ordered inside hd hD,
    sparse_pairs M d H hn inside] at h
  exact h

private theorem cert_count_both (w : List Bool) :
    w.count true+w.count false=w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp <;> omega

theorem realizesSparse (M g n D : Nat) (H : List Nat)
    (ordered : H.Pairwise (· < ·)) (inside : H.all (fun x => decide (0<x ∧ x<M)))
    (width : M+1=n+H.length) (beyond : M+1≤g+(D+1))
    (fits : sparseFits M g D H = true) :
    Realizes g n M (certificateWord M H) := by
  have intH (x : Nat) (hx : x ∈ H) : 0<x ∧ x<M := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp inside x hx
  have bd (x : Nat) (hx : x ∈ H) : x<M+1 := by have := intH x hx; omega
  have ends (x : Nat) (hx : x≤M) (hn : x∉H) :
      (certificateWord M H)[x]? = some true := by
    have i : x < (certificateWord M H).length := by simp [certificateWord]; omega
    rw [List.getElem?_eq_getElem i]
    simp [certificateWord,hn]
  have size : (certificateWord M H).length = M+1 := by simp [certificateWord]
  have h := sparse_size M H (ordered.imp fun h => Nat.ne_of_lt h) bd
  have balance := cert_count_both (certificateWord M H)
  exact ⟨size, ends 0 (by omega) (fun h => by have := intH 0 h; omega),
    ends M (by omega) (fun h => by have := intH M h; omega),
    by omega, sparseFits_sound M g D H ordered bd beyond fits⟩

theorem realizesSparseWith (M g n D : Nat) (H : List Nat) (A : Array Nat)
    (ordered : H.Pairwise (· < ·)) (inside : H.all (fun x => decide (0<x ∧ x<M)))
    (width : M+1=n+H.length) (beyond : M+1≤g+(D+1))
    (histogram : sparsePairCounter D H = A)
    (fits : sparseFitsWith M g D H A = true) :
    Realizes g n M (certificateWord M H) :=
  realizesSparse M g n D H ordered inside width beyond (by simpa [sparseFits,histogram])

#print axioms realizesSparseWith

end Golomb
