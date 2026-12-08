import Middle
import Cut

/-!
# The burden of a cut word through the rows part

For `t ≥ 2` the literal cut word is `k :: ((rows ++ k^(t-2)) ++ [k])`. Its holes
are the marks `Y` of the rows part, shifted by `k-1`, followed by the terminal
marks `W+k, …, W+(t-2)k` (`W` is the length of the rows part). This module
bounds its burden by `rowsBound`, which depends only on `Y`, `W`, `k` and `d`,
not on `t`.
-/

namespace Golomb.AW
open Golomb

/-- Marks of the rows part (starts of its gaps and its final mark), from 0. -/
def rowsMarks (even : Bool) (h : Nat) : List Nat := fromDiffs 0 (rowsOf even h)

/-- The terminal marks `W+k, W+2k, …, W+m·k`. -/
def termMarks (W k m : Nat) : List Nat := (List.range m).map (fun j => W + (j+1)*k)

theorem fromDiffs_shift (x : Nat) (δ : List Nat) :
    fromDiffs x δ = (fromDiffs 0 δ).map (· + x) := by
  induction δ generalizing x with
  | nil => simp [fromDiffs]
  | cons e δ ih =>
    simp only [fromDiffs, List.map_cons, Nat.zero_add]
    rw [ih (x+e), ih e, List.map_map]
    congr 1
    apply List.map_congr_left
    intro y _
    simp only [Function.comp_apply]
    omega

theorem fromDiffs_append (x : Nat) (u v : List Nat) :
    fromDiffs x (u ++ v) = fromDiffs x u ++ (fromDiffs (x + u.sum) v).tail := by
  induction u generalizing x with
  | nil => cases v <;> simp [fromDiffs]
  | cons e u ih => simp [fromDiffs, ih, Nat.add_assoc]

theorem fromDiffs_head (x : Nat) (δ : List Nat) : fromDiffs x δ = x :: (fromDiffs x δ).tail := by
  cases δ <;> simp [fromDiffs]

theorem termMarks_succ (W k m : Nat) : termMarks W k (m+1) = (W+k) :: termMarks (W+k) k m := by
  simp only [termMarks, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    rw [Nat.add_mul (j+1) 1 k]
    omega

theorem fromDiffs_rep (W k m : Nat) :
    (fromDiffs W (List.replicate m k)).tail = termMarks W k m := by
  induction m generalizing W with
  | zero => simp [fromDiffs, termMarks]
  | succ m ih =>
    rw [List.replicate_succ]
    simp only [fromDiffs, List.tail_cons]
    rw [fromDiffs_head, ih (W+k), termMarks_succ]

/-- Generic reduction of a word given by its gaps `a :: δ ++ [z]` to its holes. -/
theorem burden_gaps (a z d : Nat) (δ : List Nat) (pos : ∀ g ∈ a :: (δ ++ [z]), 2 ≤ g) :
    burden (materialize ((a :: (δ ++ [z])).map (·-1))) d =
      sparseBurden (a + δ.sum + z - 2) d (fromDiffs (a-1) δ) := by
  have pos1 : ∀ g ∈ a :: (δ ++ [z]), 1 ≤ g := fun g hg => Nat.le_trans (by decide) (pos g hg)
  have ha := pos a (by simp)
  let w := materialize ((a :: (δ ++ [z])).map (·-1))
  have stats := materialStats ((a :: (δ ++ [z])).map (·-1)) (by simp) (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨g, hg, rfl⟩ := hx
    have := pos g hg; omega)
  have psum := pred_sum _ pos1
  simp only [List.length_map] at stats
  have sumEq : (a :: (δ ++ [z])).sum = a + δ.sum + z := by simp [List.sum_append]; omega
  have lenW : w.length + 1 = a + δ.sum + z := by
    have := stats.2.1; simp only [w] at *; omega
  have ne : w ≠ [] := by
    intro e; have := stats.2.2.1; simp [w] at e; simp [e] at this
  have cert := word_eq_certificate w ne
  have inside : ∀ x ∈ holes w, x < w.length - 1 + 1 := by
    intro x hx; have := holes_lt w x hx; omega
  have sb := sparseBurden_eq (w.length-1) d (holes w) (holes_nodup w) inside
  rw [← cert] at sb
  change burden w d = _
  rw [sb]
  have H : holes w = fromDiffs (a-1) δ := by
    have hp := holePositions ((a :: (δ ++ [z])).map (·-1)) 0
    simp only [Nat.zero_add, List.map_id'] at hp
    change holes w = _ at hp
    rw [hp, List.map_cons, positions_fromDiffs 0 (a-1) _ (by simp), Nat.zero_add, List.map_append]
    simp only [List.map_cons, List.map_nil, List.dropLast_concat]
    rw [pred_succ_map δ (fun g hg => pos1 g (by simp [hg]))]
  rw [H, show w.length - 1 = a + δ.sum + z - 2 by omega]

private theorem unionBound (xs : List Nat) (p q : Nat → Bool) :
    xs.countP (fun a => p a || q a) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : p a <;> cases k : q a <;> simp [h,k] <;> omega

/-- Pairs in a list followed by strictly larger entries. -/
theorem count_append_le (Y T : List Nat) (d : Nat)
    (above : ∀ τ ∈ T, ∀ y ∈ Y, y < τ) :
    Cut.count (Y ++ T) d ≤
      Cut.count Y d + Y.countP (fun y => T.contains (y+d)) + Cut.count T d := by
  unfold Cut.count
  rw [List.countP_append]
  have first : Y.countP (fun y => (Y ++ T).contains (y+d)) ≤
      Y.countP (fun y => Y.contains (y+d)) + Y.countP (fun y => T.contains (y+d)) := by
    apply Nat.le_trans _ (unionBound Y _ _)
    apply List.countP_mono_left
    intro y _ hit
    simpa [List.contains_iff_mem] using hit
  have second : T.countP (fun τ => (Y ++ T).contains (τ+d)) =
      T.countP (fun τ => T.contains (τ+d)) := by
    apply List.countP_congr
    intro τ hτ
    have notY : τ + d ∉ Y := by
      intro m; have := above τ hτ (τ+d) m; omega
    simp [notY]
  omega

theorem countP_range_lt (m c : Nat) :
    (List.range m).countP (fun j => decide (j < c)) = min m c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : m < c <;> simp [h] <;> omega

theorem mem_termMarks {W k m τ : Nat} (hτ : τ ∈ termMarks W k m) :
    ∃ j, j < m ∧ τ = W + (j+1)*k := by
  simp only [termMarks, List.mem_map, List.mem_range] at hτ
  obtain ⟨j, hj, rfl⟩ := hτ
  exact ⟨j, hj, rfl⟩

/-- Pairs among the terminal marks. -/
theorem count_termMarks (W k m d : Nat) (hk : 0 < k) :
    Cut.count (termMarks W k m) d ≤ (if d % k = 0 then m - d / k else 0) := by
  unfold Cut.count termMarks
  rw [List.countP_map]
  by_cases dk : d % k = 0
  · simp only [dk, ite_true]
    have e : d = d / k * k := by have := Nat.div_add_mod d k; rw [dk] at this; simpa [Nat.mul_comm] using this.symm
    have le : (List.range m).countP ((fun x => ((List.range m).map (fun j => W + (j+1)*k)).contains (x+d)) ∘
        (fun j => W + (j+1)*k)) ≤ (List.range m).countP (fun j => decide (j < m - d / k)) := by
      apply List.countP_mono_left
      intro j hj hit
      simp only [Function.comp_apply, List.contains_iff_mem, List.mem_map, List.mem_range] at hit
      obtain ⟨j', hj', eq⟩ := hit
      have hjm := List.mem_range.mp hj
      have : (j'+1)*k = (j+1)*k + d / k * k := by omega
      have : j' + 1 = j + 1 + d / k := by
        rw [← Nat.add_mul] at this
        exact Nat.eq_of_mul_eq_mul_right hk this
      simp; omega
    rw [countP_range_lt] at le
    omega
  · simp only [dk, ite_false, Nat.le_zero, List.countP_eq_zero]
    intro j _ hit
    simp only [Function.comp_apply, List.contains_iff_mem, List.mem_map, List.mem_range] at hit
    obtain ⟨j', _, eq⟩ := hit
    apply dk
    have : d = (j' - j) * k := by rw [Nat.sub_mul]; rw [Nat.add_mul, Nat.add_mul] at eq; omega
    rw [this, Nat.mul_mod_left]

theorem countP_range_ge (m c : Nat) :
    (List.range m).countP (fun j => decide (c ≤ j)) = m - c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : c ≤ m <;> simp [h] <;> omega

/-- Terminal marks in the right window. -/
theorem right_termMarks (W k m d : Nat) (hk : 0 < k) :
    (termMarks W k m).countP (fun τ => decide (W + (m+2)*k - 1 - d ≤ τ + (k-1))) ≤ min m (d / k) := by
  unfold termMarks
  rw [List.countP_map]
  have le : (List.range m).countP ((fun τ => decide (W + (m+2)*k - 1 - d ≤ τ + (k-1))) ∘
      (fun j => W + (j+1)*k)) ≤ (List.range m).countP (fun j => decide (m - d / k ≤ j)) := by
    apply List.countP_mono_left
    intro j hj hit
    simp only [Function.comp_apply, decide_eq_true_eq] at hit ⊢
    have hjm := List.mem_range.mp hj
    have e1 : (m+2)*k = (j+1)*k + (m-j)*k + k := by
      rw [show m + 2 = (j+1) + (m-j) + 1 by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have key : (m - j) * k ≤ d := by
      rw [e1] at hit; omega
    have := (Nat.le_div_iff_mul_le hk).mpr key
    omega
  rw [countP_range_ge] at le
  generalize d / k = q at le ⊢
  omega


/-- Length of the rows part. -/
def rowsLen (even : Bool) (h : Nat) : Nat := (rowsOf even h).sum

/-- The burden bound for `t ≥ 2`; it does not depend on `t`. -/
def rowsBound (even : Bool) (h d : Nat) : Nat :=
  Cut.count (rowsMarks even h) d +
    (rowsMarks even h).countP (fun y =>
      (termMarks (rowsLen even h) (cutoff even h) (cutoff even h - 3)).contains (y+d)) +
    (if d % cutoff even h = 0 then (cutoff even h - 3) - d / cutoff even h else 0) +
    (rowsMarks even h).countP (fun y => decide (y + (cutoff even h - 1) < d)) +
    min (cutoff even h - 3) (d / cutoff even h) +
    (rowsMarks even h).countP (fun y => decide (rowsLen even h + cutoff even h ≤ y + d))

theorem cutWord_t2 (even : Bool) (h t : Nat) (t2 : 2 ≤ t) :
    cutWord even h t = cutoff even h ::
      ((rowsOf even h ++ List.replicate (t-2) (cutoff even h)) ++ [cutoff even h]) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s+2 := ⟨t-2, by omega⟩
  have word : prefixWord even h (s+2) =
      (rowsOf even h ++ List.replicate (s+1) (cutoff even h)) ++ [cutoff even h] := by
    rw [prefix_eq, List.replicate_succ' (n := s+1), List.append_assoc]
  unfold cutWord
  simp only [show 2 ≤ s+2 by omega, ite_true]
  rw [word]
  have len : (rowsOf even h ++ List.replicate (s+1) (cutoff even h)).length =
      ((rowsOf even h ++ List.replicate (s+1) (cutoff even h)) ++ [cutoff even h]).length - 1 := by
    simp
  rw [List.drop_left' len, List.take_left' len, List.replicate_succ']
  simp

theorem termMarks_mono {W k m m' τ : Nat} (le : m ≤ m') (hτ : τ ∈ termMarks W k m) :
    τ ∈ termMarks W k m' := by
  obtain ⟨j, hj, rfl⟩ := mem_termMarks hτ
  simp only [termMarks, List.mem_map, List.mem_range]
  exact ⟨j, by omega, rfl⟩

theorem termMarks_ge {W k m τ : Nat} (hτ : τ ∈ termMarks W k m) : W + k ≤ τ := by
  obtain ⟨j, _, rfl⟩ := mem_termMarks hτ
  have : k ≤ (j+1)*k := Nat.le_mul_of_pos_left k (by omega)
  omega

/-- **Boundary decomposition.** For `t ≥ 2` the burden of the literal cut word
is at most `rowsBound`. -/
theorem burden_t2 (even : Bool) (h t d : Nat) (hh : 1 ≤ h) (t2 : 2 ≤ t)
    (htk : t < cutoff even h) (hd : d ≤ rowsLen even h + cutoff even h) :
    burden (witnessWord even h t) d ≤ rowsBound even h d := by
  let k := cutoff even h
  let W := rowsLen even h
  let Y := rowsMarks even h
  let T := termMarks W k (t-2)
  have hk : 3 ≤ k := by simp only [k, cutoff]; split <;> omega
  have pos := cutPos even h t hh
  rw [cutWord_t2 even h t t2] at pos
  have wEq : witnessWord even h t = materialize ((k :: ((rowsOf even h ++
      List.replicate (t-2) k) ++ [k])).map (·-1)) := by
    unfold witnessWord runLengths; rw [cutWord_t2 even h t t2]
  rw [wEq, burden_gaps k k d _ (fun g hg => (pos g hg).1)]
  have sumδ : (rowsOf even h ++ List.replicate (t-2) k).sum = W + (t-2)*k := by
    simp [List.sum_append, List.sum_replicate_nat, W, rowsLen]
  have holesEq : fromDiffs (k-1) (rowsOf even h ++ List.replicate (t-2) k) =
      (Y ++ T).map (· + (k-1)) := by
    rw [fromDiffs_shift, fromDiffs_append, fromDiffs_rep]
    simp [Y, T, W, rowsMarks, rowsLen]
  rw [sumδ, holesEq]
  unfold sparseBurden
  -- pairs
  have pairsEq : ((Y ++ T).map (· + (k-1))).countP (fun x => ((Y ++ T).map (· + (k-1))).contains (x+d)) =
      Cut.count (Y ++ T) d := Cut.translateCount (Y ++ T) (k-1) d
  have Yle : ∀ y ∈ Y, y ≤ W := by
    intro y hy; have := fromDiffs_le 0 (rowsOf even h) y hy; simp [W, rowsLen] at this ⊢; omega
  have above : ∀ τ ∈ T, ∀ y ∈ Y, y < τ := by
    intro τ hτ y hy; have := termMarks_ge hτ; have := Yle y hy; omega
  have split := count_append_le Y T d above
  have termPairs : Cut.count T d ≤ (if d % k = 0 then (k-3) - d / k else 0) := by
    have := count_termMarks W k (t-2) d (by omega)
    change Cut.count T d ≤ _ at this
    split <;> split at this <;> omega
  have cross : Y.countP (fun y => T.contains (y+d)) ≤
      Y.countP (fun y => (termMarks W k (k-3)).contains (y+d)) := by
    apply List.countP_mono_left
    intro y _ hit
    simp only [List.contains_iff_mem] at hit ⊢
    exact termMarks_mono (by omega) hit
  -- left end
  have leftEq : ((Y ++ T).map (· + (k-1))).countP (fun x => decide (x < d)) =
      Y.countP (fun y => decide (y + (k-1) < d)) := by
    rw [List.countP_map, List.countP_append]
    have zero : T.countP ((fun x => decide (x < d)) ∘ (· + (k-1))) = 0 := by
      apply List.countP_eq_zero.mpr
      intro τ hτ; have := termMarks_ge hτ; simp; omega
    rw [zero, Nat.add_zero]; rfl
  -- right end
  have Msimp : k + (W + (t-2)*k) + k - 2 + 1 - d = W + ((t-2)+2)*k - 1 - d := by
    rw [Nat.add_mul (t-2) 2 k]; omega
  have rightLe : ((Y ++ T).map (· + (k-1))).countP
      (fun x => decide (k + (W + (t-2)*k) + k - 2 + 1 - d ≤ x)) ≤
      Y.countP (fun y => decide (W + k ≤ y + d)) + min (k-3) (d / k) := by
    rw [List.countP_map, List.countP_append, Msimp]
    have termR := right_termMarks W k (t-2) d (by omega)
    have tEq : T.countP ((fun x => decide (W + (t-2+2)*k - 1 - d ≤ x)) ∘ (· + (k-1))) =
        (termMarks W k (t-2)).countP (fun τ => decide (W + (t-2+2)*k - 1 - d ≤ τ + (k-1))) := rfl
    have yLe : Y.countP ((fun x => decide (W + (t-2+2)*k - 1 - d ≤ x)) ∘ (· + (k-1))) ≤
        Y.countP (fun y => decide (W + k ≤ y + d)) := by
      apply List.countP_mono_left
      intro y _ hit
      simp only [Function.comp_apply, decide_eq_true_eq] at hit ⊢
      have : k ≤ (t-2+2)*k - k := by
        rw [show t-2+2 = (t-1)+1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
        exact Nat.le_mul_of_pos_left k (by omega)
      omega
    have mm : min (t-2) (d / k) ≤ min (k-3) (d / k) := by
      generalize d / k = q; omega
    omega
  rw [pairsEq, leftEq]
  unfold rowsBound
  simp only [k, W, Y] at *
  omega

#print axioms burden_t2

end Golomb.AW
