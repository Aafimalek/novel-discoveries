import Families

/-!
# Pairs between two arithmetic progressions

`cross (ap b s n) (ap b' s' n') d` counts `i < n` with `b + i s + d = b' + j s'`
for some `j < n'`. When the label `j - i` (inside a row) or `j + a - i` (between
consecutive rows) is bounded, the count splits into one term per label, and each
term is an explicit indicator.
-/

namespace Golomb.AW
open Golomb

/-- Sum of `f ℓ` over `L₀ ≤ ℓ < L₀ + m`. -/
def lsum (f : Nat → Nat) (L₀ : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => f (L₀ + m) + lsum f L₀ m

theorem lsum_mono (f g : Nat → Nat) (L₀ m : Nat) (le : ∀ ℓ, L₀ ≤ ℓ → ℓ < L₀ + m → f ℓ ≤ g ℓ) :
    lsum f L₀ m ≤ lsum g L₀ m := by
  induction m with
  | zero => simp [lsum]
  | succ m ih =>
    simp only [lsum]
    have := le (L₀ + m) (by omega) (by omega)
    have := ih (fun ℓ h1 h2 => le ℓ h1 (by omega))
    omega

/-- Union bound over a window of labels. -/
theorem countP_window (xs : List Nat) (P : Nat → Nat → Bool) (L₀ m : Nat) (Q : Nat → Bool)
    (hQ : ∀ x ∈ xs, Q x = true → ∃ ℓ, L₀ ≤ ℓ ∧ ℓ < L₀ + m ∧ P ℓ x = true) :
    xs.countP Q ≤ lsum (fun ℓ => xs.countP (P ℓ)) L₀ m := by
  induction m generalizing Q with
  | zero =>
    simp only [lsum, Nat.le_zero, List.countP_eq_zero]
    intro x hx q
    obtain ⟨ℓ, h1, h2, _⟩ := hQ x hx q
    omega
  | succ m ih =>
    simp only [lsum]
    have split : xs.countP Q ≤
        xs.countP (P (L₀ + m)) + xs.countP (fun x => Q x && !P (L₀ + m) x) := by
      clear ih hQ
      induction xs with
      | nil => simp
      | cons y ys ihx =>
        simp only [List.countP_cons]
        cases a : Q y <;> cases b : P (L₀ + m) y <;> simp [a, b] <;> omega
    have rest := ih (fun x => Q x && !P (L₀ + m) x) (by
      intro x hx q
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at q
      obtain ⟨ℓ, h1, h2, p⟩ := hQ x hx q.1
      refine ⟨ℓ, h1, ?_, p⟩
      by_cases e : ℓ = L₀ + m
      · subst e; rw [p] at q; simp at q
      · omega)
    omega

/-- The count of `i < n` whose partner index is `i + ℓ`, inside one row. -/
def labelW (b s n b' s' n' d ℓ : Nat) : Nat :=
  (List.range n).countP (fun i => decide (i + ℓ < n' ∧ b + i*s + d = b' + (i+ℓ)*s'))

/-- **Inside a row.** If steps differ by at most one, the second base lies within
one step of the first, and `d` is positive, every pair has label `j - i` in
`[0, L)` with `b + d + n < L s'`. -/
theorem cross_within (b s n b' s' n' d L : Nat) (hs : s ≤ s' + 1) (hs' : s' ≤ s + 1)
    (hb : b' + n ≤ b + s') (hd : 0 < d) (hL : b + d + n < L * s') :
    cross (ap b s n) (ap b' s' n') d ≤ lsum (fun ℓ => labelW b s n b' s' n' d ℓ) 0 L := by
  unfold cross ap labelW
  rw [List.countP_map]
  apply countP_window
  intro i hi hit
  simp only [Function.comp_apply, List.contains_iff_mem, List.mem_map, List.mem_range] at hit
  obtain ⟨j, hj, eq⟩ := hit
  have hin := List.mem_range.mp hi
  -- i ≤ j
  have ij : i ≤ j := by
    apply Classical.byContradiction
    intro c
    have c' : j + 1 ≤ i := by omega
    have m1 := Nat.mul_le_mul_right s' c'
    have m2 := Nat.mul_le_mul_left i hs'
    rw [Nat.add_mul, Nat.one_mul] at m1
    rw [Nat.mul_add, Nat.mul_one] at m2
    omega
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, j = i + ℓ := ⟨j - i, by omega⟩
  refine ⟨ℓ, by omega, ?_, by simp [hj, eq.symm]⟩
  apply Classical.byContradiction
  intro c
  have c' : L ≤ ℓ := by omega
  have m1 := Nat.mul_le_mul_right s' c'
  have m2 := Nat.mul_le_mul_left i hs
  rw [Nat.add_mul] at eq
  rw [Nat.mul_add, Nat.mul_one] at m2
  omega

/-- Equal steps: every `i` with room has the same partner condition. -/
theorem labelW_equal (b s n b' n' d ℓ : Nat) :
    labelW b s n b' s n' d ℓ ≤ (if b + d = b' + ℓ*s then n' - ℓ else 0) := by
  unfold labelW
  by_cases e : b + d = b' + ℓ*s
  · simp only [e, ite_true]
    have := countP_range_lt n (n' - ℓ)
    have le : (List.range n).countP (fun i => decide (i + ℓ < n' ∧ b + i*s + d = b' + (i+ℓ)*s)) ≤
        (List.range n).countP (fun i => decide (i < n' - ℓ)) := by
      apply List.countP_mono_left; intro i _ h; simp at h ⊢; omega
    omega
  · simp only [e, ite_false, Nat.le_zero, List.countP_eq_zero]
    intro i _ h
    simp only [decide_eq_true_eq] at h
    rw [Nat.add_mul] at h
    omega

theorem countP_range_eq (n c : Nat) (Q : Prop) [Decidable Q] :
    (List.range n).countP (fun i => decide (i = c ∧ Q)) = (if c < n ∧ Q then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases q : Q <;> by_cases e : n = c
    · subst e; simp [q]
    · simp [q, e]; by_cases h : c < n <;> simp [h] <;> omega
    · simp [q, e]
    · simp [q, e]

/-- Steps `s' + 1` then `s'`: the partner condition fixes `i`. -/
theorem labelW_down (b s' n b' n' d ℓ : Nat) :
    labelW b (s'+1) n b' s' n' d ℓ ≤
      (if b + d ≤ b' + ℓ*s' ∧ b' + ℓ*s' - (b + d) < n ∧ b' + ℓ*s' - (b + d) + ℓ < n' then 1 else 0) := by
  unfold labelW
  have key : ∀ i, (i + ℓ < n' ∧ b + i*(s'+1) + d = b' + (i+ℓ)*s') ↔
      (i = b' + ℓ*s' - (b + d) ∧ (b + d ≤ b' + ℓ*s' ∧ b' + ℓ*s' - (b + d) + ℓ < n')) := by
    intro i; constructor
    · rintro ⟨h1, e⟩; rw [Nat.mul_succ, Nat.add_mul] at e
      exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨e1, h2, h1⟩
      refine ⟨by omega, ?_⟩
      rw [Nat.mul_succ, Nat.add_mul]; omega
  rw [List.countP_congr (fun i _ => by rw [decide_eq_decide.mpr (key i)]), countP_range_eq]
  by_cases c : b + d ≤ b' + ℓ*s' ∧ b' + ℓ*s' - (b + d) < n ∧ b' + ℓ*s' - (b + d) + ℓ < n'
  · simp only [c, and_self, true_and, ite_true]; exact Nat.le_refl 1
  · simp only [c, ite_false]
    split
    · next h => exact absurd ⟨h.2.1, h.1, h.2.2⟩ c
    · omega

/-- Steps `s` then `s + 1`. -/
theorem labelW_up (b s n b' n' d ℓ : Nat) :
    labelW b s n b' (s+1) n' d ℓ ≤
      (if b' + ℓ*(s+1) ≤ b + d ∧ b + d - (b' + ℓ*(s+1)) < n ∧ b + d - (b' + ℓ*(s+1)) + ℓ < n'
        then 1 else 0) := by
  unfold labelW
  have key : ∀ i, (i + ℓ < n' ∧ b + i*s + d = b' + (i+ℓ)*(s+1)) ↔
      (i = b + d - (b' + ℓ*(s+1)) ∧ (b' + ℓ*(s+1) ≤ b + d ∧ b + d - (b' + ℓ*(s+1)) + ℓ < n')) := by
    intro i; constructor
    · rintro ⟨h1, e⟩; rw [Nat.add_mul, Nat.mul_succ i] at e
      exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨e1, h2, h1⟩
      refine ⟨by omega, ?_⟩
      rw [Nat.add_mul, Nat.mul_succ i]; omega
  rw [List.countP_congr (fun i _ => by rw [decide_eq_decide.mpr (key i)]), countP_range_eq]
  by_cases c : b' + ℓ*(s+1) ≤ b + d ∧ b + d - (b' + ℓ*(s+1)) < n ∧ b + d - (b' + ℓ*(s+1)) + ℓ < n'
  · simp only [c, and_self, true_and, ite_true]; exact Nat.le_refl 1
  · simp only [c, ite_false]
    split
    · next h => exact absurd ⟨h.2.1, h.1, h.2.2⟩ c
    · omega

/-- The count of `i < n` whose partner `j` in the next row has `j + a = σ + i`. -/
def labelA (b s n B s'' n'' d a σ : Nat) : Nat :=
  (List.range n).countP (fun i => (List.range n'').any
    (fun j => j + a == σ + i && b + i*s + d == B + j*s''))

/-- **Between consecutive rows.** With `a s ≤ B + e`, `B ≤ a s + e'` and the next
row's step `s'' ≤ s`, every pair has label `σ = j + a - i` in `[L₀, L₀ + m)`. -/
theorem cross_adjacent (b s n B s'' n'' d a e e' L₀ m : Nat) (hn : n ≤ a + 1)
    (hs : s'' ≤ s) (hs0 : 0 < s'') (hB : a*s ≤ B + e) (hB' : B ≤ a*s + e')
    (lo : L₀ = 0 ∨ L₀*s + e' ≤ b + d) (hi : b + d + e < (L₀ + m)*s'') :
    cross (ap b s n) (ap B s'' n'') d ≤ lsum (fun σ => labelA b s n B s'' n'' d a σ) L₀ m := by
  unfold cross ap labelA
  rw [List.countP_map]
  apply countP_window
  intro i hi hit
  simp only [Function.comp_apply, List.contains_iff_mem, List.mem_map, List.mem_range] at hit
  obtain ⟨j, hj, eq⟩ := hit
  have hin := List.mem_range.mp hi
  obtain ⟨σ, hσ⟩ : ∃ σ, j + a = σ + i := ⟨j + a - i, by omega⟩
  refine ⟨σ, ?_, ?_, ?_⟩
  · -- σ s ≥ b + d - e'
    rcases lo with lo | lo
    · omega
    apply Classical.byContradiction; intro c
    have c' : σ + 1 ≤ L₀ := by omega
    have m1 := Nat.mul_le_mul_right s c'
    have m2 := Nat.mul_le_mul_left j hs
    have m3 : (j + a) * s = (σ + i) * s := by rw [hσ]
    rw [Nat.add_mul, Nat.add_mul] at m3
    rw [Nat.add_mul, Nat.one_mul] at m1
    omega
  · apply Classical.byContradiction; intro c
    have c' : L₀ + m ≤ σ := by omega
    have m1 := Nat.mul_le_mul_right s'' c'
    have ia : i ≤ a := by omega
    have m5 := Nat.mul_le_mul_left (a - i) hs
    rw [Nat.sub_mul, Nat.sub_mul] at m5
    have m6 := Nat.mul_le_mul_right s ia
    have m7 := Nat.mul_le_mul_right s'' ia
    have m3 : (j + a) * s'' = (σ + i) * s'' := by rw [hσ]
    rw [Nat.add_mul, Nat.add_mul] at m3
    omega
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    exact ⟨j, hj, hσ, eq.symm⟩

/-- With unequal steps, each label has at most one `i`. -/
theorem labelA_le (b s n B s'' n'' d a σ : Nat) (hs : s'' < s) :
    labelA b s n B s'' n'' d a σ ≤
      (if ∃ i, i < n ∧ ∃ j, j < n'' ∧ j + a = σ + i ∧ b + i*s + d = B + j*s'' then 1 else 0) := by
  unfold labelA
  split
  · next h =>
    obtain ⟨i₀, hi₀, j₀, hj₀, e₀, q₀⟩ := h
    have only : ∀ i, i < n → (List.range n'').any
        (fun j => j + a == σ + i && b + i*s + d == B + j*s'') = true → i = i₀ := by
      intro i _ hit
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hit
      obtain ⟨j, _, e, q⟩ := hit
      apply Classical.byContradiction; intro ne
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · obtain ⟨t, rfl⟩ : ∃ t, i₀ = i + (t+1) := ⟨i₀ - i - 1, by omega⟩
        have ej : j₀ = j + (t+1) := by omega
        subst ej
        rw [Nat.add_mul i (t+1) s, Nat.add_mul j (t+1) s''] at q₀
        have := Nat.mul_lt_mul_of_pos_left hs (show 0 < t+1 by omega)
        omega
      · obtain ⟨t, rfl⟩ : ∃ t, i = i₀ + (t+1) := ⟨i - i₀ - 1, by omega⟩
        have ej : j = j₀ + (t+1) := by omega
        subst ej
        rw [Nat.add_mul i₀ (t+1) s, Nat.add_mul j₀ (t+1) s''] at q
        have := Nat.mul_lt_mul_of_pos_left hs (show 0 < t+1 by omega)
        omega
    have le : (List.range n).countP (fun i => (List.range n'').any
        (fun j => j + a == σ + i && b + i*s + d == B + j*s'')) ≤
        (List.range n).countP (fun i => decide (i = i₀ ∧ True)) := by
      apply List.countP_mono_left
      intro i hi hit
      simp [only i (List.mem_range.mp hi) hit]
    rw [countP_range_eq] at le
    split at le <;> omega
  · next h =>
    simp only [Nat.le_zero, List.countP_eq_zero]
    intro i hi hit
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hit
    obtain ⟨j, hj, e, q⟩ := hit
    exact h ⟨i, List.mem_range.mp hi, j, hj, e, q⟩

/-- `cross_within` with a lower end `L₀` for the labels. -/
theorem cross_within' (b s n b' s' n' d L₀ m : Nat) (hs : s ≤ s' + 1) (hs' : s' ≤ s + 1)
    (hb : b' + n ≤ b + s') (hd : 0 < d) (hn : n ≤ s') (hL : b + d + n < (L₀ + m) * s')
    (hL₀ : L₀ = 0 ∨ b' + L₀ * s' ≤ b + d) :
    cross (ap b s n) (ap b' s' n') d ≤ lsum (fun ℓ => labelW b s n b' s' n' d ℓ) L₀ m := by
  unfold cross ap labelW
  rw [List.countP_map]
  apply countP_window
  intro i hi hit
  simp only [Function.comp_apply, List.contains_iff_mem, List.mem_map, List.mem_range] at hit
  obtain ⟨j, hj, eq⟩ := hit
  have hin := List.mem_range.mp hi
  have ij : i ≤ j := by
    apply Classical.byContradiction
    intro c
    have c' : j + 1 ≤ i := by omega
    have m1 := Nat.mul_le_mul_right s' c'
    have m2 := Nat.mul_le_mul_left i hs'
    rw [Nat.add_mul, Nat.one_mul] at m1
    rw [Nat.mul_add, Nat.mul_one] at m2
    omega
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, j = i + ℓ := ⟨j - i, by omega⟩
  refine ⟨ℓ, ?_, ?_, by simp [hj, eq.symm]⟩
  · rcases hL₀ with h0 | h0
    · omega
    apply Classical.byContradiction
    intro c
    have c' : ℓ + 1 ≤ L₀ := by omega
    have m1 := Nat.mul_le_mul_right s' c'
    have m2 := Nat.mul_le_mul_left i hs'
    rw [Nat.add_mul] at eq
    rw [Nat.add_mul, Nat.one_mul] at m1
    rw [Nat.mul_add, Nat.mul_one] at m2
    omega
  · apply Classical.byContradiction
    intro c
    have c' : L₀ + m ≤ ℓ := by omega
    have m1 := Nat.mul_le_mul_right s' c'
    have m2 := Nat.mul_le_mul_left i hs
    rw [Nat.add_mul] at eq
    rw [Nat.mul_add, Nat.mul_one] at m2
    omega

end Golomb.AW
