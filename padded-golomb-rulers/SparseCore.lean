import FiniteCore

namespace Golomb

private theorem aligned_false_count (a b : List Bool) :
    aligned false a b = (List.range a.length).countP
      (fun i => a[i]? == some false && b[i]? == some false) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => simp [aligned]
    | cons y b =>
      rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
      cases x <;> cases y <;> simp [aligned, Function.comp_def, ih, Nat.add_comm]

private theorem count_false_range (w : List Bool) :
    w.count false = (List.range w.length).countP (fun i => w[i]? == some false) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    cases x <;> simp [Function.comp_def, ih]

theorem cert_false (M : Nat) (H : List Nat) (i : Nat) :
    (certificateWord M H)[i]? = some false ↔ i < M+1 ∧ i ∈ H := by
  by_cases h : i < M+1
  · have j : i < (certificateWord M H).length := by simpa [certificateWord]
    rw [List.getElem?_eq_getElem j]
    simp [certificateWord, h]
  · have j : (certificateWord M H).length ≤ i := by simp [certificateWord]; omega
    rw [List.getElem?_eq_none j]
    simp [h]

private theorem countP_agree (a b : List Nat) (p q : Nat → Bool)
    (ha : a.Nodup) (hb : b.Nodup)
    (same : ∀ x, (x ∈ a ∧ p x = true) ↔ (x ∈ b ∧ q x = true)) :
    a.countP p = b.countP q := by
  simp only [List.countP_eq_length_filter]
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset (ha.filter _)
    intro x hx
    simpa only [List.mem_filter] using (same x).mp (List.mem_filter.mp hx)
  · apply List.Nodup.length_le_of_subset (hb.filter _)
    intro x hx
    simpa only [List.mem_filter] using (same x).mpr (List.mem_filter.mp hx)

theorem sparse_pairs (M d : Nat) (H : List Nat) (hn : H.Nodup)
    (inside : ∀ x ∈ H, x < M+1) :
    pairs false d (certificateWord M H) = H.countP (fun x => H.contains (x+d)) := by
  unfold pairs
  rw [aligned_false_count]
  apply countP_agree _ _ _ _ List.nodup_range hn
  intro x
  simp only [List.mem_range, Bool.and_eq_true, beq_iff_eq, List.getElem?_drop,
    List.contains_iff_mem, cert_false]
  have size : (certificateWord M H).length = M+1 := by simp [certificateWord]
  rw [size]
  constructor
  · intro h
    exact ⟨h.2.1.2, by simpa [Nat.add_comm] using h.2.2.2⟩
  · intro h
    exact ⟨inside x h.1,⟨inside x h.1,h.1⟩, by
      rw [Nat.add_comm d x]
      exact ⟨inside _ h.2,h.2⟩⟩

theorem sparse_prefix (M d : Nat) (H : List Nat) (hn : H.Nodup)
    (inside : ∀ x ∈ H, x < M+1) :
    ((certificateWord M H).take d).count false = H.countP (fun x => decide (x<d)) := by
  rw [count_false_range]
  apply countP_agree _ _ _ _ List.nodup_range hn
  intro x
  have size : (certificateWord M H).length = M+1 := by simp [certificateWord]
  simp only [List.mem_range, List.length_take, size, beq_iff_eq, List.getElem?_take,
    decide_eq_true_eq]
  by_cases e : x<d
  · simp only [e, ite_true, cert_false, and_true]
    constructor
    · exact fun h => h.2.2
    · exact fun h => ⟨Nat.lt_min.mpr ⟨e,inside x h⟩,inside x h,h⟩
  · simp [e]

theorem sparse_suffix (M d : Nat) (H : List Nat) (hn : H.Nodup)
    (inside : ∀ x ∈ H, x < M+1) :
    ((certificateWord M H).drop (M+1-d)).count false =
      H.countP (fun x => decide (M+1-d≤x)) := by
  let w := certificateWord M H
  have eq := congrArg (List.count false) (List.take_append_drop (M+1-d) w)
  rw [List.count_append, sparse_prefix M (M+1-d) H hn inside] at eq
  have tot := sparse_prefix M (M+1) H hn inside
  rw [List.take_of_length_le (by simp [certificateWord])] at tot
  have fix : H.countP (fun x => decide (x<M+1)) = H.length := by
    calc
      _ = H.countP (fun _ => true) := by
        apply List.countP_congr
        intro x hx
        simp [inside x hx]
      _ = _ := congrFun List.countP_true H
  have parts : H.countP (fun x => decide (x<M+1-d)) +
      H.countP (fun x => decide (M+1-d≤x)) = H.length := by
    clear eq tot fix inside hn w
    induction H with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x < M+1-d
      · have n : ¬ M+1-d ≤ x := by omega
        simp only [List.countP_cons, List.length_cons, h,n, decide_true, decide_false,
          ite_true, Bool.false_eq_true, ite_false]
        omega
      · have n : M+1-d ≤ x := by omega
        simp only [List.countP_cons, List.length_cons, h,n, decide_true, decide_false,
          ite_true, Bool.false_eq_true, ite_false]
        omega
  change w.count false = _ at tot
  change (w.drop (M+1-d)).count false = _
  omega

/-- The total number of holes is determined by the sparse certificate. -/
theorem sparse_size (M : Nat) (H : List Nat) (hn : H.Nodup)
    (inside : ∀ x ∈ H, x < M+1) :
    (certificateWord M H).count false = H.length := by
  have all := sparse_prefix M (M+1) H hn inside
  rw [List.take_of_length_le (by simp [certificateWord])] at all
  rw [all, ← congrFun List.countP_true H]
  apply List.countP_congr
  intro x hx
  simp [inside x hx]

def sparseBurden (M d : Nat) (H : List Nat) :=
  H.countP (fun x => H.contains (x+d)) +
    H.countP (fun x => decide (x<d)) +
    H.countP (fun x => decide (M+1-d≤x))

/-- The sparse count is the burden on the actual Boolean mark word. -/
theorem sparseBurden_eq (M d : Nat) (H : List Nat) (hn : H.Nodup)
    (inside : ∀ x ∈ H, x < M+1) :
    burden (certificateWord M H) d = sparseBurden M d H := by
  unfold burden sparseBurden
  rw [sparse_pairs M d H hn inside, sparse_prefix M d H hn inside]
  have size : (certificateWord M H).length = M+1 := by simp [certificateWord]
  rw [size, sparse_suffix M d H hn inside]

/-- Complement counting certifies the mark cap; checking the large distances
does not require inspecting any coordinates. -/
theorem sparse_admissible (M g D : Nat) (H : List Nat) (hn : H.Nodup)
    (inside : ∀ x ∈ H, x < M+1) (beyond : M+1 ≤ g+(D+1))
    (tested : ∀ d, 0<d → d≤D → d≤M+1 → M+1+sparseBurden M d H≤g+d+2*H.length) :
    Admissible g (certificateWord M H) := by
  intro d pos
  have size : (certificateWord M H).length = M+1 := by simp [certificateWord]
  by_cases h : d≤D ∧ d≤M+1
  · have ident := complementIdentity (certificateWord M H) d
    rw [size, sparse_size M H hn inside, sparseBurden_eq M d H hn inside] at ident
    have v := tested d pos h.1 h.2
    omega
  · have crude := widthAboveCap (certificateWord M H) d
    rw [size] at crude
    omega

#print axioms sparse_admissible


/-- Linear-time check of strict ordering for the certificate coordinates. -/
def adjacentSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | x::y::ys => decide (x<y) && adjacentSorted (y::ys)

theorem adjacentSorted_sound (xs : List Nat) :
    adjacentSorted xs = true → xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [adjacentSorted, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨first,rest⟩
      have order := ih rest
      rw [List.pairwise_cons]
      refine ⟨?_,order⟩
      intro z hz
      rcases List.mem_cons.mp hz with e|inside
      · simpa [e] using first
      · exact Nat.lt_trans first ((List.pairwise_cons.mp order).1 z inside)

end Golomb
