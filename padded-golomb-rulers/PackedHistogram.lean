import SparseHistogram
namespace Golomb

def packCounts (B : Nat) (es : List Nat) : Nat :=
  es.foldl (fun acc e => acc+B^e) 0

private theorem packCounts_eq_sum (B : Nat) (es : List Nat) :
    packCounts B es = (es.map (fun e => B^e)).sum := by
  rw [List.sum_eq_foldl,List.foldl_map]
  rfl

def lowerEntries : List Nat → List Nat
  | [] => []
  | 0 :: es => lowerEntries es
  | (e+1) :: es => e :: lowerEntries es

private theorem pack_lower (B : Nat) (es : List Nat) :
    packCounts B es = es.count 0 + B * packCounts B (lowerEntries es) := by
  simp only [packCounts_eq_sum]
  induction es with
  | nil => simp [lowerEntries]
  | cons e es ih =>
    cases e with
    | zero =>
      simp only [List.map_cons,List.sum_cons,Nat.pow_zero,lowerEntries,
        List.count_cons,beq_self_eq_true,ite_true]
      omega
    | succ e =>
      simp only [List.map_cons,List.sum_cons,Nat.pow_succ',lowerEntries,
        List.count_cons,beq_iff_eq,Nat.succ_ne_zero,ite_false,Nat.add_zero,Nat.mul_add]
      omega

private theorem lower_count (d : Nat) (es : List Nat) :
    (lowerEntries es).count d = es.count (d+1) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [lowerEntries, ih, List.count_cons]

theorem pack_digit (B d : Nat) (es : List Nat) (Bpos : 0<B)
    (space : ∀ j, es.count j < B) :
    packCounts B es / B^d % B = es.count d := by
  induction d generalizing es with
  | zero =>
    rw [Nat.pow_zero,Nat.div_one,pack_lower,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (space 0)]
  | succ d ih =>
    rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,pack_lower B es,Nat.add_mul_div_left _ _ Bpos,
      Nat.div_eq_of_lt (space 0),Nat.zero_add]
    rw [ih, lower_count]
    intro j
    rw [lower_count]
    exact space (j+1)


private theorem fromDistances_pos (x D : Nat) (ys : List Nat)
    (later : ∀ y ∈ ys, x<y) :
    ∀ d ∈ fromDistances x D ys, 0<d ∧ d≤D := by
  induction ys with
  | nil => simp [fromDistances]
  | cons y ys ih =>
    have gt := later y (by simp)
    by_cases h : y≤x+D
    · simp only [fromDistances,ite_eq_left h,List.mem_cons]
      intro d hd
      rcases hd with e|r
      · omega
      · exact ih (fun z hz => later z (by simp [hz])) d r
    · simp [fromDistances,h]

private theorem differenceEntries_pos (D : Nat) (H : List Nat)
    (sorted : H.Pairwise (· < ·)) :
    ∀ d ∈ differenceEntries D H, 0<d ∧ d≤D := by
  induction H with
  | nil => simp [differenceEntries]
  | cons x xs ih =>
    obtain ⟨later,ss⟩ := List.pairwise_cons.mp sorted
    intro d hd
    rw [differenceEntries,List.mem_append] at hd
    exact hd.elim (fromDistances_pos x D xs later d) (ih ss d)

theorem packedPair_sound (D d : Nat) (H : List Nat)
    (sorted : H.Pairwise (· < ·)) (pos : 0<d) (limit : d≤D) :
    packCounts (H.length+1) (differenceEntries D H) / (H.length+1)^d % (H.length+1) =
      H.countP (fun x => H.contains (x+d)) := by
  have cnt (j : Nat) : (differenceEntries D H).count j < H.length+1 := by
    by_cases h : 0<j ∧ j≤D
    · rw [count_differenceEntries D j H sorted h.1 h.2]
      exact Nat.lt_succ_of_le List.countP_le_length
    · have notMem : j∉differenceEntries D H := fun m => h (differenceEntries_pos D H sorted j m)
      simp [List.count_eq_zero.mpr notMem]
  rw [pack_digit _ _ _ (by omega) cnt, count_differenceEntries D d H sorted pos limit]

def packedFitsWith (M g D : Nat) (H : List Nat) (A : Nat) : Bool :=
  let B := H.length+1
  (List.range D).all fun i =>
    let d := i+1
    decide (M+1 + (A / B^d % B +
      H.countP (fun x => decide (x<d)) +
      H.countP (fun x => decide (M+1-d≤x))) ≤ g+d+2*H.length)

theorem realizesPacked (M g n D : Nat) (H : List Nat) (A : Nat)
    (ordered : H.Pairwise (· < ·)) (inside : H.all (fun x => decide (0<x ∧ x<M)))
    (width : M+1=n+H.length) (beyond : M+1≤g+(D+1))
    (packed : packCounts (H.length+1) (differenceEntries D H) = A)
    (fits : packedFitsWith M g D H A = true) :
    Realizes g n M (certificateWord M H) := by
  apply realizesSparse M g n D H ordered inside width beyond
  unfold sparseFits sparseFitsWith packedFitsWith at *
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at fits ⊢
  intro i hi
  have h := fits i hi
  have p : 0<i+1 := by omega
  have l : i+1≤D := by omega
  rw [← packed, packedPair_sound D (i+1) H ordered p l] at h
  rw [sparsePairCounter, histogram_count D (i+1) _ l,
    count_differenceEntries D (i+1) H ordered p l]
  exact h

#print axioms realizesPacked
end Golomb
