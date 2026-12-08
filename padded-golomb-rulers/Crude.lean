import BandCore

/-!
# Large distances: a uniform bound for `d ≥ 264 h`

For large `d` the label windows grow with `d/h`, so the band certificates do
not apply. Here every label is symbolic:

* a row has at most one label per phase pair with unequal steps, and at most
  one label per phase pair into the next row;
* an equal-step (spike) family pins its row, so each label contributes at
  most `h - ℓ`;
* longer jumps start in the first `A` rows.

With `Q = d / (12 h)` the windows, far rows and boundary allowance are linear
in `Q`, and the resulting quadratic inequality holds once `Q ≥ 22`.
-/

namespace Golomb.AW
open Golomb

theorem lsum_eq_zero (f : Nat → Nat) (L₀ m : Nat) (z : ∀ ℓ, L₀ ≤ ℓ → ℓ < L₀ + m → f ℓ = 0) :
    lsum f L₀ m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [lsum]
    rw [z (L₀ + m) (by omega) (by omega), ih (fun ℓ h1 h2 => z ℓ h1 (by omega))]

/-- At most one term of a 0/1 window sum is nonzero. -/
theorem lsum_le_one (f : Nat → Nat) (L₀ m : Nat) (le1 : ∀ ℓ, f ℓ ≤ 1)
    (uniq : ∀ ℓ ℓ', L₀ ≤ ℓ → ℓ < ℓ' → ℓ' < L₀ + m → f ℓ = 0 ∨ f ℓ' = 0) :
    lsum f L₀ m ≤ 1 := by
  induction m with
  | zero => simp [lsum]
  | succ m ih =>
    simp only [lsum]
    have ih' := ih (fun ℓ ℓ' h1 h2 h3 => uniq ℓ ℓ' h1 h2 (by omega))
    by_cases z : f (L₀ + m) = 0
    · omega
    · have rest : lsum f L₀ m = 0 := lsum_eq_zero f L₀ m (fun ℓ h1 h2 => by
        rcases uniq ℓ (L₀ + m) h1 (by omega) (by omega) with e | e
        · exact e
        · exact absurd e z)
      have := le1 (L₀ + m)
      omega

theorem lsum_le_mul (f : Nat → Nat) (L₀ m G : Nat) (le : ∀ ℓ, L₀ ≤ ℓ → ℓ < L₀ + m → f ℓ ≤ G) :
    lsum f L₀ m ≤ m * G := by
  induction m with
  | zero => simp [lsum]
  | succ m ih =>
    simp only [lsum]
    have := le (L₀ + m) (by omega) (by omega)
    have := ih (fun ℓ h1 h2 => le ℓ h1 (by omega))
    rw [Nat.succ_mul]; omega

theorem rsum_one (R : Nat) : rsum (fun _ => 1) R = R := by
  induction R with
  | zero => rfl
  | succ R ih => simp only [rsum, ih]; omega

/-- Steps `s' + 1` and `s'`: one label per row. -/
theorem lsum_labelW_down (b s' n b' n' d L₀ m : Nat) (hn : n ≤ s') :
    lsum (fun ℓ => labelW b (s'+1) n b' s' n' d ℓ) L₀ m ≤ 1 := by
  apply lsum_le_one
  · intro ℓ; have := labelW_down b s' n b' n' d ℓ; split at this <;> omega
  · intro ℓ ℓ' _ lt _
    have a := labelW_down b s' n b' n' d ℓ
    have a' := labelW_down b s' n b' n' d ℓ'
    have m : (ℓ+1)*s' ≤ ℓ'*s' := Nat.mul_le_mul_right s' (by omega)
    rw [Nat.succ_mul] at m
    split at a <;> split at a' <;> omega

/-- Steps `s` and `s + 1`: one label per row. -/
theorem lsum_labelW_up (b s n b' n' d L₀ m : Nat) (hn : n ≤ s + 1) :
    lsum (fun ℓ => labelW b s n b' (s+1) n' d ℓ) L₀ m ≤ 1 := by
  apply lsum_le_one
  · intro ℓ; have := labelW_up b s n b' n' d ℓ; split at this <;> omega
  · intro ℓ ℓ' _ lt _
    have a := labelW_up b s n b' n' d ℓ
    have a' := labelW_up b s n b' n' d ℓ'
    have m : (ℓ+1)*(s+1) ≤ ℓ'*(s+1) := Nat.mul_le_mul_right (s+1) (by omega)
    rw [Nat.succ_mul] at m
    split at a <;> split at a' <;> omega

/-- Pairs into the next row: one label per row. -/
theorem lsum_labelA (b s n B s'' n'' d a L₀ m : Nat) (hs : s'' < s) (hs0 : 0 < s'')
    (hk : (n - 1) * (s - s'') < s'') :
    lsum (fun σ => labelA b s n B s'' n'' d a σ) L₀ m ≤ 1 := by
  apply lsum_le_one
  · intro σ; have := labelA_le b s n B s'' n'' d a σ hs; split at this <;> omega
  · intro σ σ' _ lt _
    have c := labelA_le b s n B s'' n'' d a σ hs
    have c' := labelA_le b s n B s'' n'' d a σ' hs
    split at c
    · split at c'
      · next h1 h2 =>
        exfalso
        obtain ⟨i, hi, j, hj, e1, q1⟩ := h1
        obtain ⟨i', hi', j', hj', e2, q2⟩ := h2
        obtain ⟨τ, hτ⟩ : ∃ τ, σ' = σ + τ + 1 := ⟨σ' - σ - 1, by omega⟩
        by_cases ii : i ≤ i'
        · obtain ⟨δ, rfl⟩ : ∃ δ, i' = i + δ := ⟨i' - i, by omega⟩
          have hj' : j' = j + τ + 1 + δ := by omega
          subst hj'
          have x1 : (i + δ) * s = i * s + δ * s := Nat.add_mul i δ s
          have x2 : (j + τ + 1 + δ) * s'' = j * s'' + τ * s'' + s'' + δ * s'' := by
            simp only [Nat.add_mul, Nat.one_mul]
          have x3 : δ * s = δ * s'' + δ * (s - s'') := by
            rw [← Nat.mul_add]; congr 1; omega
          have x4 : δ * (s - s'') ≤ (n - 1) * (s - s'') := Nat.mul_le_mul_right _ (by omega)
          omega
        · obtain ⟨δ, hδ⟩ : ∃ δ, i = i' + δ + 1 := ⟨i - i' - 1, by omega⟩
          subst hδ
          have hj : j + τ + 1 = j' + δ + 1 := by omega
          have x1 : (i' + δ + 1) * s = i' * s + (δ + 1) * s := by
            rw [Nat.add_assoc, Nat.add_mul]
          have x2 : (j + τ + 1) * s'' = (j' + δ + 1) * s'' := by rw [hj]
          have x3 : (j + τ + 1) * s'' = j * s'' + τ * s'' + s'' := by
            simp only [Nat.add_mul, Nat.one_mul]
          have x4 : (j' + δ + 1) * s'' = j' * s'' + (δ + 1) * s'' := by
            rw [Nat.add_assoc, Nat.add_mul]
          have x5 : (δ + 1) * s'' ≤ (δ + 1) * s := Nat.mul_le_mul_left _ (by omega)
          omega
      · omega
    · omega

/-- A family whose condition holds in at most one row. -/
theorem rsum_unique_le (C : Nat → Prop) [DecidablePred C] (g : Nat → Nat) (R G : Nat)
    (uniq : ∀ r r', 1 ≤ r → r < r' → r' ≤ R → C r → C r' → False)
    (bd : ∀ r, 1 ≤ r → r ≤ R → C r → g r ≤ G) :
    rsum (fun r => if C r then g r else 0) R ≤ G := by
  by_cases ex : ∃ r, 1 ≤ r ∧ r ≤ R ∧ C r
  · obtain ⟨r₀, h1, h2, c₀⟩ := ex
    refine spikeBound1 C g r₀ R G (fun r a b c => ?_) (fun _ _ => bd r₀ h1 h2 c₀)
    rcases Nat.lt_trichotomy r r₀ with lt | eq | gt
    · exact (uniq r r₀ a lt h2 c c₀).elim
    · exact eq
    · exact (uniq r₀ r h1 gt b c₀ c).elim
  · have := rsum_zero_of_not C g R (fun r a b c => ex ⟨r, a, b, c⟩)
    omega

theorem spkUniqO_0_0 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : oB h r 0 + d = oB h r 0 + ℓ * oS h r 0)
    (c' : oB h r' 0 + d = oB h r' 0 + ℓ * oS h r' 0) : False := by
  have e : oS h r' 0 = oS h r 0 + 2 * (r' - r) := by simp only [oS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [oB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkO_0_0 (h d ℓ : Nat) (hd : 0 < d) : FWO h d 0 0 ℓ ≤ h - ℓ := by
  unfold FWO
  refine Nat.le_trans (famEq (fun r => oB h r 0) (fun r => oS h r 0) (fun r => oN r 0)
    (fun r => oB h r 0) (fun r => oN r 0) d ℓ (h-1)) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqO_0_0 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [oN]; omega

theorem spkUniqO_0_1 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : oB h r 0 + d = oB h r 1 + ℓ * oS h r 0)
    (c' : oB h r' 0 + d = oB h r' 1 + ℓ * oS h r' 0) : False := by
  have e : oS h r' 0 = oS h r 0 + 2 * (r' - r) := by simp only [oS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [oB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkO_0_1 (h d ℓ : Nat) (hd : 0 < d) : FWO h d 0 1 ℓ ≤ h - ℓ := by
  unfold FWO
  refine Nat.le_trans (famEq (fun r => oB h r 0) (fun r => oS h r 0) (fun r => oN r 0)
    (fun r => oB h r 1) (fun r => oN r 1) d ℓ (h-1)) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqO_0_1 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [oN]; omega

theorem spkUniqO_1_0 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : oB h r 1 + d = oB h r 0 + ℓ * oS h r 1)
    (c' : oB h r' 1 + d = oB h r' 0 + ℓ * oS h r' 1) : False := by
  have e : oS h r' 1 = oS h r 1 + 2 * (r' - r) := by simp only [oS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [oB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkO_1_0 (h d ℓ : Nat) (hd : 0 < d) : FWO h d 1 0 ℓ ≤ h - ℓ := by
  unfold FWO
  refine Nat.le_trans (famEq (fun r => oB h r 1) (fun r => oS h r 1) (fun r => oN r 1)
    (fun r => oB h r 0) (fun r => oN r 0) d ℓ (h-1)) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqO_1_0 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [oN]; omega

theorem spkUniqO_1_1 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : oB h r 1 + d = oB h r 1 + ℓ * oS h r 1)
    (c' : oB h r' 1 + d = oB h r' 1 + ℓ * oS h r' 1) : False := by
  have e : oS h r' 1 = oS h r 1 + 2 * (r' - r) := by simp only [oS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [oB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkO_1_1 (h d ℓ : Nat) (hd : 0 < d) : FWO h d 1 1 ℓ ≤ h - ℓ := by
  unfold FWO
  refine Nat.le_trans (famEq (fun r => oB h r 1) (fun r => oS h r 1) (fun r => oN r 1)
    (fun r => oB h r 1) (fun r => oN r 1) d ℓ (h-1)) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqO_1_1 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [oN]; omega

theorem spkUniqO_2_2 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : oB h r 2 + d = oB h r 2 + ℓ * oS h r 2)
    (c' : oB h r' 2 + d = oB h r' 2 + ℓ * oS h r' 2) : False := by
  have e : oS h r' 2 = oS h r 2 + 2 * (r' - r) := by simp only [oS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [oB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkO_2_2 (h d ℓ : Nat) (hd : 0 < d) : FWO h d 2 2 ℓ ≤ h - ℓ := by
  unfold FWO
  refine Nat.le_trans (famEq (fun r => oB h r 2) (fun r => oS h r 2) (fun r => oN r 2)
    (fun r => oB h r 2) (fun r => oN r 2) d ℓ (h-1)) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqO_2_2 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [oN]; omega

theorem spkUniqO_2_3 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : oB h r 2 + d = oB h r 3 + ℓ * oS h r 2)
    (c' : oB h r' 2 + d = oB h r' 3 + ℓ * oS h r' 2) : False := by
  have e : oS h r' 2 = oS h r 2 + 2 * (r' - r) := by simp only [oS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [oB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkO_2_3 (h d ℓ : Nat) (hd : 0 < d) : FWO h d 2 3 ℓ ≤ h - ℓ := by
  unfold FWO
  refine Nat.le_trans (famEq (fun r => oB h r 2) (fun r => oS h r 2) (fun r => oN r 2)
    (fun r => oB h r 3) (fun r => oN r 3) d ℓ (h-1)) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqO_2_3 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [oN]; omega

theorem spkUniqO_3_2 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : oB h r 3 + d = oB h r 2 + ℓ * oS h r 3)
    (c' : oB h r' 3 + d = oB h r' 2 + ℓ * oS h r' 3) : False := by
  have e : oS h r' 3 = oS h r 3 + 2 * (r' - r) := by simp only [oS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [oB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkO_3_2 (h d ℓ : Nat) (hd : 0 < d) : FWO h d 3 2 ℓ ≤ h - ℓ := by
  unfold FWO
  refine Nat.le_trans (famEq (fun r => oB h r 3) (fun r => oS h r 3) (fun r => oN r 3)
    (fun r => oB h r 2) (fun r => oN r 2) d ℓ (h-1)) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqO_3_2 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [oN]; omega

theorem spkUniqO_3_3 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : oB h r 3 + d = oB h r 3 + ℓ * oS h r 3)
    (c' : oB h r' 3 + d = oB h r' 3 + ℓ * oS h r' 3) : False := by
  have e : oS h r' 3 = oS h r 3 + 2 * (r' - r) := by simp only [oS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [oB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkO_3_3 (h d ℓ : Nat) (hd : 0 < d) : FWO h d 3 3 ℓ ≤ h - ℓ := by
  unfold FWO
  refine Nat.le_trans (famEq (fun r => oB h r 3) (fun r => oS h r 3) (fun r => oN r 3)
    (fun r => oB h r 3) (fun r => oN r 3) d ℓ (h-1)) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqO_3_3 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [oN]; omega

theorem nsO_0_2 (h d L₀ m : Nat) : lsum (fun ℓ => FWO h d 0 2 ℓ) L₀ m ≤ (h-1) := by
  unfold FWO
  rw [← rsum_lsum (fun r ℓ => labelW (oB h r 0) (oS h r 0) (oN r 0) (oB h r 2)
    (oS h r 2) (oN r 2) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  have hs : oS h r 0 = oS h r 2 + 1 := by simp only [oS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_down _ _ _ _ _ _ _ _ (by simp only [oN, oS]; omega)

theorem nsO_0_3 (h d L₀ m : Nat) : lsum (fun ℓ => FWO h d 0 3 ℓ) L₀ m ≤ (h-1) := by
  unfold FWO
  rw [← rsum_lsum (fun r ℓ => labelW (oB h r 0) (oS h r 0) (oN r 0) (oB h r 3)
    (oS h r 3) (oN r 3) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  have hs : oS h r 0 = oS h r 3 + 1 := by simp only [oS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_down _ _ _ _ _ _ _ _ (by simp only [oN, oS]; omega)

theorem nsO_1_2 (h d L₀ m : Nat) : lsum (fun ℓ => FWO h d 1 2 ℓ) L₀ m ≤ (h-1) := by
  unfold FWO
  rw [← rsum_lsum (fun r ℓ => labelW (oB h r 1) (oS h r 1) (oN r 1) (oB h r 2)
    (oS h r 2) (oN r 2) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  have hs : oS h r 1 = oS h r 2 + 1 := by simp only [oS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_down _ _ _ _ _ _ _ _ (by simp only [oN, oS]; omega)

theorem nsO_1_3 (h d L₀ m : Nat) : lsum (fun ℓ => FWO h d 1 3 ℓ) L₀ m ≤ (h-1) := by
  unfold FWO
  rw [← rsum_lsum (fun r ℓ => labelW (oB h r 1) (oS h r 1) (oN r 1) (oB h r 3)
    (oS h r 3) (oN r 3) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  have hs : oS h r 1 = oS h r 3 + 1 := by simp only [oS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_down _ _ _ _ _ _ _ _ (by simp only [oN, oS]; omega)

theorem nsO_2_0 (h d L₀ m : Nat) : lsum (fun ℓ => FWO h d 2 0 ℓ) L₀ m ≤ (h-1) := by
  unfold FWO
  rw [← rsum_lsum (fun r ℓ => labelW (oB h r 2) (oS h r 2) (oN r 2) (oB h r 0)
    (oS h r 0) (oN r 0) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  have hs : oS h r 0 = oS h r 2 + 1 := by simp only [oS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_up _ _ _ _ _ _ _ _ (by simp only [oN, oS]; omega)

theorem nsO_2_1 (h d L₀ m : Nat) : lsum (fun ℓ => FWO h d 2 1 ℓ) L₀ m ≤ (h-1) := by
  unfold FWO
  rw [← rsum_lsum (fun r ℓ => labelW (oB h r 2) (oS h r 2) (oN r 2) (oB h r 1)
    (oS h r 1) (oN r 1) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  have hs : oS h r 1 = oS h r 2 + 1 := by simp only [oS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_up _ _ _ _ _ _ _ _ (by simp only [oN, oS]; omega)

theorem nsO_3_0 (h d L₀ m : Nat) : lsum (fun ℓ => FWO h d 3 0 ℓ) L₀ m ≤ (h-1) := by
  unfold FWO
  rw [← rsum_lsum (fun r ℓ => labelW (oB h r 3) (oS h r 3) (oN r 3) (oB h r 0)
    (oS h r 0) (oN r 0) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  have hs : oS h r 0 = oS h r 3 + 1 := by simp only [oS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_up _ _ _ _ _ _ _ _ (by simp only [oN, oS]; omega)

theorem nsO_3_1 (h d L₀ m : Nat) : lsum (fun ℓ => FWO h d 3 1 ℓ) L₀ m ≤ (h-1) := by
  unfold FWO
  rw [← rsum_lsum (fun r ℓ => labelW (oB h r 3) (oS h r 3) (oN r 3) (oB h r 1)
    (oS h r 1) (oN r 1) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  have hs : oS h r 1 = oS h r 3 + 1 := by simp only [oS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_up _ _ _ _ _ _ _ _ (by simp only [oN, oS]; omega)

theorem adjO_0_0 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 0 0 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 0) (oS h r 0) (oN r 0) (oddLen h r + oB h (r-1) 0)
    (oS h (r-1) 0) (oN (r-1) 0) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 0 - oS h (r-1) 0 = 2 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_0_1 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 0 1 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 0) (oS h r 0) (oN r 0) (oddLen h r + oB h (r-1) 1)
    (oS h (r-1) 1) (oN (r-1) 1) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 0 - oS h (r-1) 1 = 2 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_0_2 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 0 2 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 0) (oS h r 0) (oN r 0) (oddLen h r + oB h (r-1) 2)
    (oS h (r-1) 2) (oN (r-1) 2) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 0 - oS h (r-1) 2 = 3 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_0_3 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 0 3 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 0) (oS h r 0) (oN r 0) (oddLen h r + oB h (r-1) 3)
    (oS h (r-1) 3) (oN (r-1) 3) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 0 - oS h (r-1) 3 = 3 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_1_0 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 1 0 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 1) (oS h r 1) (oN r 1) (oddLen h r + oB h (r-1) 0)
    (oS h (r-1) 0) (oN (r-1) 0) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 1 - oS h (r-1) 0 = 2 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_1_1 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 1 1 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 1) (oS h r 1) (oN r 1) (oddLen h r + oB h (r-1) 1)
    (oS h (r-1) 1) (oN (r-1) 1) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 1 - oS h (r-1) 1 = 2 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_1_2 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 1 2 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 1) (oS h r 1) (oN r 1) (oddLen h r + oB h (r-1) 2)
    (oS h (r-1) 2) (oN (r-1) 2) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 1 - oS h (r-1) 2 = 3 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_1_3 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 1 3 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 1) (oS h r 1) (oN r 1) (oddLen h r + oB h (r-1) 3)
    (oS h (r-1) 3) (oN (r-1) 3) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 1 - oS h (r-1) 3 = 3 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_2_0 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 2 0 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 2) (oS h r 2) (oN r 2) (oddLen h r + oB h (r-1) 0)
    (oS h (r-1) 0) (oN (r-1) 0) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 2 - oS h (r-1) 0 = 1 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_2_1 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 2 1 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 2) (oS h r 2) (oN r 2) (oddLen h r + oB h (r-1) 1)
    (oS h (r-1) 1) (oN (r-1) 1) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 2 - oS h (r-1) 1 = 1 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_2_2 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 2 2 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 2) (oS h r 2) (oN r 2) (oddLen h r + oB h (r-1) 2)
    (oS h (r-1) 2) (oN (r-1) 2) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 2 - oS h (r-1) 2 = 2 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_2_3 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 2 3 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 2) (oS h r 2) (oN r 2) (oddLen h r + oB h (r-1) 3)
    (oS h (r-1) 3) (oN (r-1) 3) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 2 - oS h (r-1) 3 = 2 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_3_0 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 3 0 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 3) (oS h r 3) (oN r 3) (oddLen h r + oB h (r-1) 0)
    (oS h (r-1) 0) (oN (r-1) 0) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 3 - oS h (r-1) 0 = 1 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_3_1 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 3 1 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 3) (oS h r 3) (oN r 3) (oddLen h r + oB h (r-1) 1)
    (oS h (r-1) 1) (oN (r-1) 1) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 3 - oS h (r-1) 1 = 1 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_3_2 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 3 2 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 3) (oS h r 3) (oN r 3) (oddLen h r + oB h (r-1) 2)
    (oS h (r-1) 2) (oN (r-1) 2) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 3 - oS h (r-1) 2 = 2 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem adjO_3_3 (h d L₀ m : Nat) : lsum (fun σ => FAO h d 3 3 σ) L₀ m ≤ (h-1) := by
  unfold FAO
  rw [← rsum_lsum (fun r σ => labelA (oB h r 3) (oS h r 3) (oN r 3) (oddLen h r + oB h (r-1) 3)
    (oS h (r-1) 3) (oN (r-1) 3) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) (h-1) (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one (h-1)))
  try dsimp only
  have hk : oS h r 3 - oS h (r-1) 3 = 2 := by simp only [oS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [oS]; omega) (by simp only [oS]; omega)
  rw [hk]; simp only [oN, oS]; omega

theorem spkUniqE_0_0 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : eB h r 0 + d = eB h r 0 + ℓ * eS h r 0)
    (c' : eB h r' 0 + d = eB h r' 0 + ℓ * eS h r' 0) : False := by
  have e : eS h r' 0 = eS h r 0 + 2 * (r' - r) := by simp only [eS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [eB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkE_0_0 (h d ℓ : Nat) (hd : 0 < d) : FWE h d 0 0 ℓ ≤ h - ℓ := by
  unfold FWE
  refine Nat.le_trans (famEq (fun r => eB h r 0) (fun r => eS h r 0) (fun r => eN r 0)
    (fun r => eB h r 0) (fun r => eN r 0) d ℓ h) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqE_0_0 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [eN]; omega

theorem spkUniqE_0_1 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : eB h r 0 + d = eB h r 1 + ℓ * eS h r 0)
    (c' : eB h r' 0 + d = eB h r' 1 + ℓ * eS h r' 0) : False := by
  have e : eS h r' 0 = eS h r 0 + 2 * (r' - r) := by simp only [eS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [eB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkE_0_1 (h d ℓ : Nat) (hd : 0 < d) : FWE h d 0 1 ℓ ≤ h - ℓ := by
  unfold FWE
  refine Nat.le_trans (famEq (fun r => eB h r 0) (fun r => eS h r 0) (fun r => eN r 0)
    (fun r => eB h r 1) (fun r => eN r 1) d ℓ h) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqE_0_1 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [eN]; omega

theorem spkUniqE_1_0 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : eB h r 1 + d = eB h r 0 + ℓ * eS h r 1)
    (c' : eB h r' 1 + d = eB h r' 0 + ℓ * eS h r' 1) : False := by
  have e : eS h r' 1 = eS h r 1 + 2 * (r' - r) := by simp only [eS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [eB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkE_1_0 (h d ℓ : Nat) (hd : 0 < d) : FWE h d 1 0 ℓ ≤ h - ℓ := by
  unfold FWE
  refine Nat.le_trans (famEq (fun r => eB h r 1) (fun r => eS h r 1) (fun r => eN r 1)
    (fun r => eB h r 0) (fun r => eN r 0) d ℓ h) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqE_1_0 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [eN]; omega

theorem spkUniqE_1_1 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : eB h r 1 + d = eB h r 1 + ℓ * eS h r 1)
    (c' : eB h r' 1 + d = eB h r' 1 + ℓ * eS h r' 1) : False := by
  have e : eS h r' 1 = eS h r 1 + 2 * (r' - r) := by simp only [eS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [eB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkE_1_1 (h d ℓ : Nat) (hd : 0 < d) : FWE h d 1 1 ℓ ≤ h - ℓ := by
  unfold FWE
  refine Nat.le_trans (famEq (fun r => eB h r 1) (fun r => eS h r 1) (fun r => eN r 1)
    (fun r => eB h r 1) (fun r => eN r 1) d ℓ h) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqE_1_1 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [eN]; omega

theorem spkUniqE_2_2 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : eB h r 2 + d = eB h r 2 + ℓ * eS h r 2)
    (c' : eB h r' 2 + d = eB h r' 2 + ℓ * eS h r' 2) : False := by
  have e : eS h r' 2 = eS h r 2 + 2 * (r' - r) := by simp only [eS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [eB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkE_2_2 (h d ℓ : Nat) (hd : 0 < d) : FWE h d 2 2 ℓ ≤ h - ℓ := by
  unfold FWE
  refine Nat.le_trans (famEq (fun r => eB h r 2) (fun r => eS h r 2) (fun r => eN r 2)
    (fun r => eB h r 2) (fun r => eN r 2) d ℓ h) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqE_2_2 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [eN]; omega

theorem spkUniqE_2_3 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : eB h r 2 + d = eB h r 3 + ℓ * eS h r 2)
    (c' : eB h r' 2 + d = eB h r' 3 + ℓ * eS h r' 2) : False := by
  have e : eS h r' 2 = eS h r 2 + 2 * (r' - r) := by simp only [eS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [eB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkE_2_3 (h d ℓ : Nat) (hd : 0 < d) : FWE h d 2 3 ℓ ≤ h - ℓ := by
  unfold FWE
  refine Nat.le_trans (famEq (fun r => eB h r 2) (fun r => eS h r 2) (fun r => eN r 2)
    (fun r => eB h r 3) (fun r => eN r 3) d ℓ h) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqE_2_3 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [eN]; omega

theorem spkUniqE_3_2 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : eB h r 3 + d = eB h r 2 + ℓ * eS h r 3)
    (c' : eB h r' 3 + d = eB h r' 2 + ℓ * eS h r' 3) : False := by
  have e : eS h r' 3 = eS h r 3 + 2 * (r' - r) := by simp only [eS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [eB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkE_3_2 (h d ℓ : Nat) (hd : 0 < d) : FWE h d 3 2 ℓ ≤ h - ℓ := by
  unfold FWE
  refine Nat.le_trans (famEq (fun r => eB h r 3) (fun r => eS h r 3) (fun r => eN r 3)
    (fun r => eB h r 2) (fun r => eN r 2) d ℓ h) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqE_3_2 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [eN]; omega

theorem spkUniqE_3_3 (h d ℓ r r' : Nat) (hd : 0 < d) (lt : r < r')
    (c : eB h r 3 + d = eB h r 3 + ℓ * eS h r 3)
    (c' : eB h r' 3 + d = eB h r' 3 + ℓ * eS h r' 3) : False := by
  have e : eS h r' 3 = eS h r 3 + 2 * (r' - r) := by simp only [eS]; omega
  rw [e, Nat.mul_add, Nat.mul_left_comm ℓ 2 (r' - r)] at c'
  have m : ℓ = 0 ∨ r' - r ≤ ℓ * (r' - r) := by
    rcases Nat.eq_zero_or_pos ℓ with z | p
    · exact Or.inl z
    · exact Or.inr (Nat.le_mul_of_pos_left _ p)
  simp only [eB] at c c'
  rcases m with z | m
  · subst z; simp only [Nat.zero_mul, Nat.add_zero] at c c'; omega
  · omega

theorem spkE_3_3 (h d ℓ : Nat) (hd : 0 < d) : FWE h d 3 3 ℓ ≤ h - ℓ := by
  unfold FWE
  refine Nat.le_trans (famEq (fun r => eB h r 3) (fun r => eS h r 3) (fun r => eN r 3)
    (fun r => eB h r 3) (fun r => eN r 3) d ℓ h) ?_
  apply rsum_unique_le
  · intro r r' _ lt _ c c'; exact spkUniqE_3_3 h d ℓ r r' hd lt c c'
  · intro r _ h2 _; simp only [eN]; omega

theorem nsE_0_2 (h d L₀ m : Nat) : lsum (fun ℓ => FWE h d 0 2 ℓ) L₀ m ≤ h := by
  unfold FWE
  rw [← rsum_lsum (fun r ℓ => labelW (eB h r 0) (eS h r 0) (eN r 0) (eB h r 2)
    (eS h r 2) (eN r 2) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  have hs : eS h r 0 = eS h r 2 + 1 := by simp only [eS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_down _ _ _ _ _ _ _ _ (by simp only [eN, eS]; omega)

theorem nsE_0_3 (h d L₀ m : Nat) : lsum (fun ℓ => FWE h d 0 3 ℓ) L₀ m ≤ h := by
  unfold FWE
  rw [← rsum_lsum (fun r ℓ => labelW (eB h r 0) (eS h r 0) (eN r 0) (eB h r 3)
    (eS h r 3) (eN r 3) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  have hs : eS h r 0 = eS h r 3 + 1 := by simp only [eS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_down _ _ _ _ _ _ _ _ (by simp only [eN, eS]; omega)

theorem nsE_1_2 (h d L₀ m : Nat) : lsum (fun ℓ => FWE h d 1 2 ℓ) L₀ m ≤ h := by
  unfold FWE
  rw [← rsum_lsum (fun r ℓ => labelW (eB h r 1) (eS h r 1) (eN r 1) (eB h r 2)
    (eS h r 2) (eN r 2) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  have hs : eS h r 1 = eS h r 2 + 1 := by simp only [eS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_down _ _ _ _ _ _ _ _ (by simp only [eN, eS]; omega)

theorem nsE_1_3 (h d L₀ m : Nat) : lsum (fun ℓ => FWE h d 1 3 ℓ) L₀ m ≤ h := by
  unfold FWE
  rw [← rsum_lsum (fun r ℓ => labelW (eB h r 1) (eS h r 1) (eN r 1) (eB h r 3)
    (eS h r 3) (eN r 3) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  have hs : eS h r 1 = eS h r 3 + 1 := by simp only [eS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_down _ _ _ _ _ _ _ _ (by simp only [eN, eS]; omega)

theorem nsE_2_0 (h d L₀ m : Nat) : lsum (fun ℓ => FWE h d 2 0 ℓ) L₀ m ≤ h := by
  unfold FWE
  rw [← rsum_lsum (fun r ℓ => labelW (eB h r 2) (eS h r 2) (eN r 2) (eB h r 0)
    (eS h r 0) (eN r 0) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  have hs : eS h r 0 = eS h r 2 + 1 := by simp only [eS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_up _ _ _ _ _ _ _ _ (by simp only [eN, eS]; omega)

theorem nsE_2_1 (h d L₀ m : Nat) : lsum (fun ℓ => FWE h d 2 1 ℓ) L₀ m ≤ h := by
  unfold FWE
  rw [← rsum_lsum (fun r ℓ => labelW (eB h r 2) (eS h r 2) (eN r 2) (eB h r 1)
    (eS h r 1) (eN r 1) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  have hs : eS h r 1 = eS h r 2 + 1 := by simp only [eS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_up _ _ _ _ _ _ _ _ (by simp only [eN, eS]; omega)

theorem nsE_3_0 (h d L₀ m : Nat) : lsum (fun ℓ => FWE h d 3 0 ℓ) L₀ m ≤ h := by
  unfold FWE
  rw [← rsum_lsum (fun r ℓ => labelW (eB h r 3) (eS h r 3) (eN r 3) (eB h r 0)
    (eS h r 0) (eN r 0) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  have hs : eS h r 0 = eS h r 3 + 1 := by simp only [eS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_up _ _ _ _ _ _ _ _ (by simp only [eN, eS]; omega)

theorem nsE_3_1 (h d L₀ m : Nat) : lsum (fun ℓ => FWE h d 3 1 ℓ) L₀ m ≤ h := by
  unfold FWE
  rw [← rsum_lsum (fun r ℓ => labelW (eB h r 3) (eS h r 3) (eN r 3) (eB h r 1)
    (eS h r 1) (eN r 1) d ℓ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  have hs : eS h r 1 = eS h r 3 + 1 := by simp only [eS]; omega
  try dsimp only
  rw [hs]
  exact lsum_labelW_up _ _ _ _ _ _ _ _ (by simp only [eN, eS]; omega)

theorem adjE_0_0 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 0 0 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 0) (eS h r 0) (eN r 0) (evenLen h r + eB h (r-1) 0)
    (eS h (r-1) 0) (eN (r-1) 0) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 0 - eS h (r-1) 0 = 2 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_0_1 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 0 1 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 0) (eS h r 0) (eN r 0) (evenLen h r + eB h (r-1) 1)
    (eS h (r-1) 1) (eN (r-1) 1) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 0 - eS h (r-1) 1 = 2 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_0_2 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 0 2 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 0) (eS h r 0) (eN r 0) (evenLen h r + eB h (r-1) 2)
    (eS h (r-1) 2) (eN (r-1) 2) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 0 - eS h (r-1) 2 = 3 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_0_3 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 0 3 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 0) (eS h r 0) (eN r 0) (evenLen h r + eB h (r-1) 3)
    (eS h (r-1) 3) (eN (r-1) 3) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 0 - eS h (r-1) 3 = 3 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_1_0 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 1 0 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 1) (eS h r 1) (eN r 1) (evenLen h r + eB h (r-1) 0)
    (eS h (r-1) 0) (eN (r-1) 0) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 1 - eS h (r-1) 0 = 2 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_1_1 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 1 1 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 1) (eS h r 1) (eN r 1) (evenLen h r + eB h (r-1) 1)
    (eS h (r-1) 1) (eN (r-1) 1) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 1 - eS h (r-1) 1 = 2 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_1_2 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 1 2 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 1) (eS h r 1) (eN r 1) (evenLen h r + eB h (r-1) 2)
    (eS h (r-1) 2) (eN (r-1) 2) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 1 - eS h (r-1) 2 = 3 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_1_3 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 1 3 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 1) (eS h r 1) (eN r 1) (evenLen h r + eB h (r-1) 3)
    (eS h (r-1) 3) (eN (r-1) 3) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 1 - eS h (r-1) 3 = 3 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_2_0 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 2 0 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 2) (eS h r 2) (eN r 2) (evenLen h r + eB h (r-1) 0)
    (eS h (r-1) 0) (eN (r-1) 0) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 2 - eS h (r-1) 0 = 1 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_2_1 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 2 1 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 2) (eS h r 2) (eN r 2) (evenLen h r + eB h (r-1) 1)
    (eS h (r-1) 1) (eN (r-1) 1) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 2 - eS h (r-1) 1 = 1 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_2_2 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 2 2 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 2) (eS h r 2) (eN r 2) (evenLen h r + eB h (r-1) 2)
    (eS h (r-1) 2) (eN (r-1) 2) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 2 - eS h (r-1) 2 = 2 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_2_3 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 2 3 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 2) (eS h r 2) (eN r 2) (evenLen h r + eB h (r-1) 3)
    (eS h (r-1) 3) (eN (r-1) 3) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 2 - eS h (r-1) 3 = 2 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_3_0 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 3 0 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 3) (eS h r 3) (eN r 3) (evenLen h r + eB h (r-1) 0)
    (eS h (r-1) 0) (eN (r-1) 0) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 3 - eS h (r-1) 0 = 1 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_3_1 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 3 1 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 3) (eS h r 3) (eN r 3) (evenLen h r + eB h (r-1) 1)
    (eS h (r-1) 1) (eN (r-1) 1) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 3 - eS h (r-1) 1 = 1 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_3_2 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 3 2 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 3) (eS h r 3) (eN r 3) (evenLen h r + eB h (r-1) 2)
    (eS h (r-1) 2) (eN (r-1) 2) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 3 - eS h (r-1) 2 = 2 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

theorem adjE_3_3 (h d L₀ m : Nat) : lsum (fun σ => FAE h d 3 3 σ) L₀ m ≤ h := by
  unfold FAE
  rw [← rsum_lsum (fun r σ => labelA (eB h r 3) (eS h r 3) (eN r 3) (evenLen h r + eB h (r-1) 3)
    (eS h (r-1) 3) (eN (r-1) 3) d r σ)]
  refine Nat.le_trans (rsum_mono _ (fun _ => 1) h (fun r h1 h2 => ?_)) (Nat.le_of_eq (rsum_one h))
  try dsimp only
  have hk : eS h r 3 - eS h (r-1) 3 = 2 := by simp only [eS]; omega
  apply lsum_labelA _ _ _ _ _ _ _ _ _ _ (by simp only [eS]; omega) (by simp only [eS]; omega)
  rw [hk]; simp only [eN, eS]; omega

/-- **Odd rows, `d ≥ 264 h`.** -/
theorem crudeO (h d : Nat) (hh : 60 ≤ h) (lo : 264 * h ≤ d) (top : 2 * d < (2*h+2)*(2*h+3)) :
    rowsPairBound false h d + bnd false h d + 1 < d := by
  have hd : 0 < d := by omega
  have q0 : d / (12*h) * (12*h) ≤ d := Nat.div_mul_le_self d (12*h)
  have q1 : d < d / (12*h) * (12*h) + 12*h := Nat.lt_div_mul_add (by omega)
  have q2 : 22 ≤ d / (12*h) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  generalize d / (12*h) = Q at q0 q1 q2
  obtain ⟨p, rfl⟩ : ∃ p, Q = p + 1 := ⟨Q - 1, by omega⟩
  have eQ : (p + 1) * (12*h) = 12*(p*h) + 12*h := by grind
  rw [eQ] at q0 q1
  -- the distance stays below 2h² + 5h + 3, so 6(p+1) ≤ h + 2
  have hup : 6*p + 4 ≤ h := by
    apply Classical.byContradiction; intro c
    have m := Nat.mul_le_mul_left (4*h) (show h + 3 ≤ 6*(p+1) by omega)
    have e1 : 4*h*(6*(p+1)) = 24*(p*h) + 24*h := by grind
    have e2 : 4*h*(h+3) = 4*(h*h) + 12*h := by grind
    have e3 : (2*h+2)*(2*h+3) = 4*(h*h) + 10*h + 6 := by grind
    omega
  obtain ⟨e, rfl⟩ : ∃ e, h = e + (2*p+1) := ⟨h - (2*p+1), by omega⟩
  have hW : ∀ r, 1 ≤ r → r ≤ e + (2*p+1) - 1 →
      d + 3*(e + (2*p+1)) + 3 + 2*r < (2*p+1 + (p+6)) * (4*(e + (2*p+1)) + 3 + 2*r) ∧
      (2*p+1 = 0 ∨ 3*(e + (2*p+1)) + 2 + r + (2*p+1)*(4*(e + (2*p+1)) + 4 + 2*r) ≤ d) := by
    intro r h1 h2
    have x1 : (2*p+1 + (p+6)) * (4*(e + (2*p+1)) + 3 + 2*r) =
        12*(p*(e + (2*p+1))) + 28*(e + (2*p+1)) + 9*p + 21 + (3*p+7)*(2*r) := by grind
    have m1 : 2*r ≤ (3*p+7)*(2*r) := Nat.le_mul_of_pos_left _ (by omega)
    have m2 := Nat.mul_le_mul_left (2*p+1) (show 4*(e + (2*p+1)) + 4 + 2*r ≤ 6*(e + (2*p+1)) + 2 by omega)
    have x2 : (2*p+1) * (6*(e + (2*p+1)) + 2) = 12*(p*(e + (2*p+1))) + 6*(e + (2*p+1)) + 4*p + 2 := by grind
    exact ⟨by omega, Or.inr (by omega)⟩
  have hA : ∀ r, 2 ≤ r → r ≤ e + (2*p+1) - 1 →
      d + 3*(e + (2*p+1)) + 2 + r < (0 + (3*p+7)) * (4*(e + (2*p+1)) + 1 + 2*r) ∧
      (0 = 0 ∨ 0*(4*(e + (2*p+1)) + 4 + 2*r) + 4*(e + (2*p+1)) + 2 + 2*r ≤ d) := by
    intro r h1 h2
    have x1 : (0 + (3*p+7)) * (4*(e + (2*p+1)) + 1 + 2*r) =
        12*(p*(e + (2*p+1))) + 28*(e + (2*p+1)) + 3*p + 7 + (3*p+7)*(2*r) := by grind
    have m1 : 2*r ≤ (3*p+7)*(2*r) := Nat.le_mul_of_pos_left _ (by omega)
    exact ⟨by omega, Or.inl rfl⟩
  have xf : (3*p+6) * (4*(e + (2*p+1)) + 4) = 12*(p*(e + (2*p+1))) + 24*(e + (2*p+1)) + 12*p + 24 := by grind
  have hp := rowsPair_le_famO (e + (2*p+1)) d (2*p+1) (p+6) 0 (3*p+7) (3*p+6) hd hW hA
    (farBoundO (e + (2*p+1)) d (3*p+6) (by omega))
  simp only [psum, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.reduceAdd] at hp
  unfold farO at hp
  have n02 := nsO_0_2 (e + (2*p+1)) d (2*p+1) (p+6)
  have n03 := nsO_0_3 (e + (2*p+1)) d (2*p+1) (p+6)
  have n12 := nsO_1_2 (e + (2*p+1)) d (2*p+1) (p+6)
  have n13 := nsO_1_3 (e + (2*p+1)) d (2*p+1) (p+6)
  have n20 := nsO_2_0 (e + (2*p+1)) d (2*p+1) (p+6)
  have n21 := nsO_2_1 (e + (2*p+1)) d (2*p+1) (p+6)
  have n30 := nsO_3_0 (e + (2*p+1)) d (2*p+1) (p+6)
  have n31 := nsO_3_1 (e + (2*p+1)) d (2*p+1) (p+6)
  have s00 := lsum_le_mul (fun ℓ => FWO (e + (2*p+1)) d 0 0 ℓ) (2*p+1) (p+6) e (fun ℓ h1 _ => Nat.le_trans (spkO_0_0 (e + (2*p+1)) d ℓ hd) (by omega))
  have s01 := lsum_le_mul (fun ℓ => FWO (e + (2*p+1)) d 0 1 ℓ) (2*p+1) (p+6) e (fun ℓ h1 _ => Nat.le_trans (spkO_0_1 (e + (2*p+1)) d ℓ hd) (by omega))
  have s10 := lsum_le_mul (fun ℓ => FWO (e + (2*p+1)) d 1 0 ℓ) (2*p+1) (p+6) e (fun ℓ h1 _ => Nat.le_trans (spkO_1_0 (e + (2*p+1)) d ℓ hd) (by omega))
  have s11 := lsum_le_mul (fun ℓ => FWO (e + (2*p+1)) d 1 1 ℓ) (2*p+1) (p+6) e (fun ℓ h1 _ => Nat.le_trans (spkO_1_1 (e + (2*p+1)) d ℓ hd) (by omega))
  have s22 := lsum_le_mul (fun ℓ => FWO (e + (2*p+1)) d 2 2 ℓ) (2*p+1) (p+6) e (fun ℓ h1 _ => Nat.le_trans (spkO_2_2 (e + (2*p+1)) d ℓ hd) (by omega))
  have s23 := lsum_le_mul (fun ℓ => FWO (e + (2*p+1)) d 2 3 ℓ) (2*p+1) (p+6) e (fun ℓ h1 _ => Nat.le_trans (spkO_2_3 (e + (2*p+1)) d ℓ hd) (by omega))
  have s32 := lsum_le_mul (fun ℓ => FWO (e + (2*p+1)) d 3 2 ℓ) (2*p+1) (p+6) e (fun ℓ h1 _ => Nat.le_trans (spkO_3_2 (e + (2*p+1)) d ℓ hd) (by omega))
  have s33 := lsum_le_mul (fun ℓ => FWO (e + (2*p+1)) d 3 3 ℓ) (2*p+1) (p+6) e (fun ℓ h1 _ => Nat.le_trans (spkO_3_3 (e + (2*p+1)) d ℓ hd) (by omega))
  have a00 := adjO_0_0 (e + (2*p+1)) d (0) (3*p+7)
  have a01 := adjO_0_1 (e + (2*p+1)) d (0) (3*p+7)
  have a02 := adjO_0_2 (e + (2*p+1)) d (0) (3*p+7)
  have a03 := adjO_0_3 (e + (2*p+1)) d (0) (3*p+7)
  have a10 := adjO_1_0 (e + (2*p+1)) d (0) (3*p+7)
  have a11 := adjO_1_1 (e + (2*p+1)) d (0) (3*p+7)
  have a12 := adjO_1_2 (e + (2*p+1)) d (0) (3*p+7)
  have a13 := adjO_1_3 (e + (2*p+1)) d (0) (3*p+7)
  have a20 := adjO_2_0 (e + (2*p+1)) d (0) (3*p+7)
  have a21 := adjO_2_1 (e + (2*p+1)) d (0) (3*p+7)
  have a22 := adjO_2_2 (e + (2*p+1)) d (0) (3*p+7)
  have a23 := adjO_2_3 (e + (2*p+1)) d (0) (3*p+7)
  have a30 := adjO_3_0 (e + (2*p+1)) d (0) (3*p+7)
  have a31 := adjO_3_1 (e + (2*p+1)) d (0) (3*p+7)
  have a32 := adjO_3_2 (e + (2*p+1)) d (0) (3*p+7)
  have a33 := adjO_3_3 (e + (2*p+1)) d (0) (3*p+7)
  have xs : (p+6) * e = p*e + 6*e := by grind
  have xa : 2*(3*p+6)*(3*p+6) = 18*(p*p) + 72*p + 72 := by grind
  have xh : p*(e + (2*p+1)) = p*e + 2*(p*p) + p := by grind
  have pe1 : 21*e ≤ p*e := Nat.mul_le_mul_right e (by omega)
  have pp1 : 21*p ≤ p*p := Nat.mul_le_mul_right p (by omega)
  have bk : d < (6*p+12) * (2*(e + (2*p+1))+1) := by
    have : (6*p+12) * (2*(e + (2*p+1))+1) = 12*(p*(e + (2*p+1))) + 24*(e + (2*p+1)) + 6*p + 12 := by grind
    omega
  have c1 : d / (2*(e + (2*p+1))+1) ≤ 6*p+11 := div_le_of _ _ _ (by omega) bk
  have c2 : (d - (2*(e + (2*p+1))+1)) / ((2*(e + (2*p+1))+1) + 1) ≤ 6*p+11 := div_le_of _ _ _ (by omega)
    (by have : (6*p+11+1) * ((2*(e + (2*p+1))+1) + 1) = (6*p+12) * (2*(e + (2*p+1))+1) + (6*p+12) := by grind
        omega)
  have hB : (if d % (2*(e + (2*p+1))+1) = 0 then ((2*(e + (2*p+1))+1) - 3) - d / (2*(e + (2*p+1))+1) else 0) ≤ 2*(e + (2*p+1)) := by
    generalize d / (2*(e + (2*p+1))+1) = q; split <;> omega
  unfold bnd
  simp only [cutoff, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]
  generalize d / (2*(e + (2*p+1))+1) = Q1 at c1 hB ⊢
  generalize (if d % (2*(e + (2*p+1))+1) = 0 then ((2*(e + (2*p+1))+1) - 3) - Q1 else 0) = BB at hB ⊢
  generalize (d - (2*(e + (2*p+1))+1)) / ((2*(e + (2*p+1))+1) + 1) = Q2 at c2 ⊢
  omega

#print axioms crudeO

/-- **Even rows, `d ≥ 264 h`.** -/
theorem crudeE (h d : Nat) (hh : 60 ≤ h) (lo : 264 * h ≤ d) (top : 2 * d < (2*h+3)*(2*h+4)) :
    rowsPairBound true h d + bnd true h d + 1 < d := by
  have hd : 0 < d := by omega
  have q0 : d / (12*h) * (12*h) ≤ d := Nat.div_mul_le_self d (12*h)
  have q1 : d < d / (12*h) * (12*h) + 12*h := Nat.lt_div_mul_add (by omega)
  have q2 : 22 ≤ d / (12*h) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  generalize d / (12*h) = Q at q0 q1 q2
  obtain ⟨p, rfl⟩ : ∃ p, Q = p + 1 := ⟨Q - 1, by omega⟩
  have eQ : (p + 1) * (12*h) = 12*(p*h) + 12*h := by grind
  rw [eQ] at q0 q1
  -- the distance stays below 2h² + 7h + 6, so 6(p+1) ≤ h + 3
  have hup : 6*p + 3 ≤ h := by
    apply Classical.byContradiction; intro c
    have m := Nat.mul_le_mul_left (4*h) (show h + 4 ≤ 6*(p+1) by omega)
    have e1 : 4*h*(6*(p+1)) = 24*(p*h) + 24*h := by grind
    have e2 : 4*h*(h+4) = 4*(h*h) + 16*h := by grind
    have e3 : (2*h+3)*(2*h+4) = 4*(h*h) + 14*h + 12 := by grind
    omega
  obtain ⟨e, rfl⟩ : ∃ e, h = e + 2*p := ⟨h - 2*p, by omega⟩
  have hW : ∀ r, 1 ≤ r → r ≤ e + 2*p →
      d + 3*(e + 2*p) + 3 + 3*r < (2*p + (p+7)) * (4*(e + 2*p) + 4 + 2*r) ∧
      (2*p = 0 ∨ 3*(e + 2*p) + 3 + 2*r + 2*p*(4*(e + 2*p) + 5 + 2*r) ≤ d) := by
    intro r h1 h2
    have x1' : (2*p + (p+7)) * (4*(e + 2*p) + 4 + 2*r) = (2*p + (p+7)) * (4*(e + 2*p) + 4) + (2*p + (p+7)) * (2*r) := by grind
    have x1'' : (2*p + (p+7)) * (2*r) ≥ 3*r := by
      have := Nat.mul_le_mul_right (2*r) (show 2 ≤ 2*p + (p+7) by omega); omega
    have x1''' : (2*p + (p+7)) * (4*(e + 2*p) + 4) = 12*(p*(e + 2*p)) + 28*(e + 2*p) + 12*p + 28 := by grind
    have m2 := Nat.mul_le_mul_left (2*p) (show 4*(e + 2*p) + 5 + 2*r ≤ 6*(e + 2*p) + 5 by omega)
    have x2 : 2*p * (6*(e + 2*p) + 5) = 12*(p*(e + 2*p)) + 10*p := by grind
    exact ⟨by omega, Or.inr (by omega)⟩
  have hA : ∀ r, 2 ≤ r → r ≤ e + 2*p →
      d + 4*(e + 2*p) + 4 + 3*r < (0 + (3*p+7)) * (4*(e + 2*p) + 2 + 2*r) ∧
      (0 = 0 ∨ 0*(4*(e + 2*p) + 5 + 2*r) + 3*(e + 2*p) + 3*r + 3 ≤ d) := by
    intro r h1 h2
    have x1 : (0 + (3*p+7)) * (4*(e + 2*p) + 2 + 2*r) = (3*p+7) * (4*(e + 2*p) + 2) + (3*p+7) * (2*r) := by grind
    have x1' : (3*p+7) * (2*r) ≥ 3*r + 4 := by
      have := Nat.mul_le_mul_right (2*r) (show 7 ≤ 3*p+7 by omega); omega
    have x1'' : (3*p+7) * (4*(e + 2*p) + 2) = 12*(p*(e + 2*p)) + 28*(e + 2*p) + 6*p + 14 := by grind
    exact ⟨by omega, Or.inl rfl⟩
  have xf : (3*p+7) * (4*(e + 2*p) + 5) = 12*(p*(e + 2*p)) + 28*(e + 2*p) + 15*p + 35 := by grind
  have hp := rowsPair_le_famE (e + 2*p) d (2*p) (p+7) 0 (3*p+7) (3*p+7) hd hW hA
    (farBoundE (e + 2*p) d (3*p+7) (by omega))
  simp only [psum, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.reduceAdd] at hp
  unfold farE at hp
  have n02 := nsE_0_2 (e + 2*p) d (2*p) (p+7)
  have n03 := nsE_0_3 (e + 2*p) d (2*p) (p+7)
  have n12 := nsE_1_2 (e + 2*p) d (2*p) (p+7)
  have n13 := nsE_1_3 (e + 2*p) d (2*p) (p+7)
  have n20 := nsE_2_0 (e + 2*p) d (2*p) (p+7)
  have n21 := nsE_2_1 (e + 2*p) d (2*p) (p+7)
  have n30 := nsE_3_0 (e + 2*p) d (2*p) (p+7)
  have n31 := nsE_3_1 (e + 2*p) d (2*p) (p+7)
  have s00 := lsum_le_mul (fun ℓ => FWE (e + 2*p) d 0 0 ℓ) (2*p) (p+7) e (fun ℓ h1 _ => Nat.le_trans (spkE_0_0 (e + 2*p) d ℓ hd) (by omega))
  have s01 := lsum_le_mul (fun ℓ => FWE (e + 2*p) d 0 1 ℓ) (2*p) (p+7) e (fun ℓ h1 _ => Nat.le_trans (spkE_0_1 (e + 2*p) d ℓ hd) (by omega))
  have s10 := lsum_le_mul (fun ℓ => FWE (e + 2*p) d 1 0 ℓ) (2*p) (p+7) e (fun ℓ h1 _ => Nat.le_trans (spkE_1_0 (e + 2*p) d ℓ hd) (by omega))
  have s11 := lsum_le_mul (fun ℓ => FWE (e + 2*p) d 1 1 ℓ) (2*p) (p+7) e (fun ℓ h1 _ => Nat.le_trans (spkE_1_1 (e + 2*p) d ℓ hd) (by omega))
  have s22 := lsum_le_mul (fun ℓ => FWE (e + 2*p) d 2 2 ℓ) (2*p) (p+7) e (fun ℓ h1 _ => Nat.le_trans (spkE_2_2 (e + 2*p) d ℓ hd) (by omega))
  have s23 := lsum_le_mul (fun ℓ => FWE (e + 2*p) d 2 3 ℓ) (2*p) (p+7) e (fun ℓ h1 _ => Nat.le_trans (spkE_2_3 (e + 2*p) d ℓ hd) (by omega))
  have s32 := lsum_le_mul (fun ℓ => FWE (e + 2*p) d 3 2 ℓ) (2*p) (p+7) e (fun ℓ h1 _ => Nat.le_trans (spkE_3_2 (e + 2*p) d ℓ hd) (by omega))
  have s33 := lsum_le_mul (fun ℓ => FWE (e + 2*p) d 3 3 ℓ) (2*p) (p+7) e (fun ℓ h1 _ => Nat.le_trans (spkE_3_3 (e + 2*p) d ℓ hd) (by omega))
  have a00 := adjE_0_0 (e + 2*p) d (0) (3*p+7)
  have a01 := adjE_0_1 (e + 2*p) d (0) (3*p+7)
  have a02 := adjE_0_2 (e + 2*p) d (0) (3*p+7)
  have a03 := adjE_0_3 (e + 2*p) d (0) (3*p+7)
  have a10 := adjE_1_0 (e + 2*p) d (0) (3*p+7)
  have a11 := adjE_1_1 (e + 2*p) d (0) (3*p+7)
  have a12 := adjE_1_2 (e + 2*p) d (0) (3*p+7)
  have a13 := adjE_1_3 (e + 2*p) d (0) (3*p+7)
  have a20 := adjE_2_0 (e + 2*p) d (0) (3*p+7)
  have a21 := adjE_2_1 (e + 2*p) d (0) (3*p+7)
  have a22 := adjE_2_2 (e + 2*p) d (0) (3*p+7)
  have a23 := adjE_2_3 (e + 2*p) d (0) (3*p+7)
  have a30 := adjE_3_0 (e + 2*p) d (0) (3*p+7)
  have a31 := adjE_3_1 (e + 2*p) d (0) (3*p+7)
  have a32 := adjE_3_2 (e + 2*p) d (0) (3*p+7)
  have a33 := adjE_3_3 (e + 2*p) d (0) (3*p+7)
  have xs : (p+7) * e = p*e + 7*e := by grind
  have xa : 2*(3*p+7)*(3*p+7) = 18*(p*p) + 84*p + 98 := by grind
  have xh : p*(e + 2*p) = p*e + 2*(p*p) + 0 := by grind
  have pe1 : 21*e ≤ p*e := Nat.mul_le_mul_right e (by omega)
  have pp1 : 21*p ≤ p*p := Nat.mul_le_mul_right p (by omega)
  have bk : d < (6*p+12) * (2*(e + 2*p)+1+1) := by
    have : (6*p+12) * (2*(e + 2*p)+1+1) = 12*(p*(e + 2*p)) + 24*(e + 2*p) + 12*p + 24 := by grind
    omega
  have c1 : d / (2*(e + 2*p)+1+1) ≤ 6*p+11 := div_le_of _ _ _ (by omega) bk
  have c2 : (d - (2*(e + 2*p)+1+1)) / ((2*(e + 2*p)+1+1) + 1) ≤ 6*p+11 := div_le_of _ _ _ (by omega)
    (by have : (6*p+11+1) * ((2*(e + 2*p)+1+1) + 1) = (6*p+12) * (2*(e + 2*p)+1+1) + (6*p+12) := by grind
        omega)
  have hB : (if d % (2*(e + 2*p)+1+1) = 0 then ((2*(e + 2*p)+1+1) - 3) - d / (2*(e + 2*p)+1+1) else 0) ≤ 2*(e + 2*p) := by
    generalize d / (2*(e + 2*p)+1+1) = q; split <;> omega
  unfold bnd
  simp only [cutoff, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]
  generalize d / (2*(e + 2*p)+1+1) = Q1 at c1 hB ⊢
  generalize (if d % (2*(e + 2*p)+1+1) = 0 then ((2*(e + 2*p)+1+1) - 3) - Q1 else 0) = BB at hB ⊢
  generalize (d - (2*(e + 2*p)+1+1)) / ((2*(e + 2*p)+1+1) + 1) = Q2 at c2 ⊢
  omega

#print axioms crudeE

end Golomb.AW
