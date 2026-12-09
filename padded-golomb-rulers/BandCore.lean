import FamLemmas

/-!
# The rows-part pair count as a sum of label families

For label windows valid at every row, `rowsPairBound` is at most four plus the
sum over phase pairs and labels of the family row sums, plus the crude count of
longer jumps.
-/

namespace Golomb.AW
open Golomb

/-- Within-row family row sum (odd). -/
def FWO (h d v w ℓ : Nat) : Nat :=
  rsum (fun r => labelW (oB h r v) (oS h r v) (oN r v) (oB h r w) (oS h r w) (oN r w) d ℓ) (h-1)

/-- Next-row family row sum (odd). -/
def FAO (h d v w σ : Nat) : Nat :=
  rsum (fun r => labelA (oB h r v) (oS h r v) (oN r v) (oddLen h r + oB h (r-1) w) (oS h (r-1) w)
    (oN (r-1) w) d r σ) (h-1)

def FWE (h d v w ℓ : Nat) : Nat :=
  rsum (fun r => labelW (eB h r v) (eS h r v) (eN r v) (eB h r w) (eS h r w) (eN r w) d ℓ) h

def FAE (h d v w σ : Nat) : Nat :=
  rsum (fun r => labelA (eB h r v) (eS h r v) (eN r v) (evenLen h r + eB h (r-1) w) (eS h (r-1) w)
    (eN (r-1) w) d r σ) h

/-- Longer jumps: rows `r ≤ A` contribute at most their size. -/
def farO (A : Nat) : Nat := 2*A*A + 3*A
def farE (A : Nat) : Nat := 2*A*A + 2*A

theorem rsum_farO (h d A : Nat) (hA : ∀ r, 2 ≤ r → oddLen h (r-1) ≤ d → r ≤ A) :
    rsum (fun r => rowFarO h r d) (h-1) ≤ farO A := by
  have step : ∀ R, rsum (fun r => rowFarO h r d) R ≤ rsum (fun r => if r ≤ A then 4*r+1 else 0) R := by
    intro R
    apply rsum_mono
    intro r _ _
    unfold rowFarO
    split
    · next c =>
      have := hA r c.1 c.2
      have len : (oddRowMarks h r 0).length = 4*r+1 := by
        simp [oddRowMarks, ap]; omega
      simp [this, len]
    · simp
  have closed : ∀ n, n ≤ A → rsum (fun r => if r ≤ A then 4*r+1 else 0) n = farO n := by
    intro n hn
    induction n with
    | zero => simp [rsum, farO]
    | succ n ihn =>
      simp only [rsum, show n+1 ≤ A from hn, ite_true, ihn (by omega), farO]
      grind
  have mono : ∀ n, n ≤ A → farO n ≤ farO A := by
    intro n hn
    unfold farO
    have := Nat.mul_le_mul hn hn
    have h2 : 2*n*n = 2*(n*n) := Nat.mul_assoc 2 n n
    have h3 : 2*A*A = 2*(A*A) := Nat.mul_assoc 2 A A
    omega
  have tot : ∀ R, rsum (fun r => if r ≤ A then 4*r+1 else 0) R ≤ farO A := by
    intro R
    induction R with
    | zero => simp [rsum, farO]
    | succ R ih =>
      by_cases c : R+1 ≤ A
      · rw [closed (R+1) c]; exact mono _ c
      · simp only [rsum, c, ite_false, Nat.zero_add]; exact ih
  exact Nat.le_trans (step _) (tot _)

theorem rsum_psum_lsum (F : Nat → Nat → Nat → Nat → Nat) (L₀ m R : Nat) :
    rsum (fun r => psum (fun v w => lsum (F r v w) L₀ m)) R =
      psum (fun v w => lsum (fun ℓ => rsum (fun r => F r v w ℓ) R) L₀ m) := by
  rw [rsum_psum]
  congr 1; funext v w
  exact rsum_lsum (fun r => F r v w) L₀ m R

theorem lsum_zero_le (L₀ m : Nat) (f : Nat → Nat) : 0 ≤ lsum f L₀ m := Nat.zero_le _

/-- **Odd rows**: the pair bound split into label families. -/
theorem rowsPair_le_famO (h d L₀W mW L₀A mA A : Nat) (hd : 0 < d)
    (hW : ∀ r, 1 ≤ r → r ≤ h - 1 → d + 3*h + 3 + 2*r < (L₀W + mW) * (4*h + 3 + 2*r) ∧
      (L₀W = 0 ∨ 3*h + 2 + r + L₀W*(4*h + 4 + 2*r) ≤ d))
    (hA : ∀ r, 2 ≤ r → r ≤ h - 1 → d + 3*h + 2 + r < (L₀A + mA) * (4*h + 1 + 2*r) ∧
      (L₀A = 0 ∨ L₀A*(4*h + 4 + 2*r) + 4*h + 2 + 2*r ≤ d))
    (hfar : ∀ r, 2 ≤ r → oddLen h (r-1) ≤ d → r ≤ A) :
    rowsPairBound false h d ≤ 4 + psum (fun v w => lsum (fun ℓ => FWO h d v w ℓ) L₀W mW) +
      psum (fun v w => lsum (fun σ => FAO h d v w σ) L₀A mA) + farO A := by
  simp only [rowsPairBound, Bool.false_eq_true, ite_false, oddRowsBound_eq]
  rw [rsum_add, rsum_add]
  have w : rsum (fun r => rowWithinO h r d) (h-1) ≤
      psum (fun v w => lsum (fun ℓ => FWO h d v w ℓ) L₀W mW) := by
    refine Nat.le_trans (rsum_mono _ _ _ (fun r h1 h2 => rowWithinO_le h r d L₀W mW hd
      (hW r h1 h2).1 (hW r h1 h2).2)) ?_
    rw [rsum_psum_lsum (fun r v w ℓ => labelW (oB h r v) (oS h r v) (oN r v) (oB h r w) (oS h r w)
      (oN r w) d ℓ)]
    exact Nat.le_refl _
  have a : rsum (fun r => rowAdjO h r d) (h-1) ≤
      psum (fun v w => lsum (fun σ => FAO h d v w σ) L₀A mA) := by
    refine Nat.le_trans (rsum_mono _ (fun r => psum (fun v w => lsum (fun σ =>
      labelA (oB h r v) (oS h r v) (oN r v) (oddLen h r + oB h (r-1) w) (oS h (r-1) w)
        (oN (r-1) w) d r σ) L₀A mA)) _ (fun r h1 h2 => ?_)) ?_
    · by_cases r2 : 2 ≤ r
      · exact rowAdjO_le h r d L₀A mA r2 (hA r r2 h2).1 (hA r r2 h2).2
      · simp [rowAdjO, r2]
    · rw [rsum_psum_lsum (fun r v w σ => labelA (oB h r v) (oS h r v) (oN r v)
        (oddLen h r + oB h (r-1) w) (oS h (r-1) w) (oN (r-1) w) d r σ)]
      exact Nat.le_refl _
  have f := rsum_farO h d A hfar
  omega

#print axioms rowsPair_le_famO

theorem rsum_farE (h d A : Nat) (hA : ∀ r, 2 ≤ r → evenLen h (r-1) ≤ d → r ≤ A) :
    rsum (fun r => rowFarE h r d) h ≤ farE A := by
  have step : ∀ R, rsum (fun r => rowFarE h r d) R ≤ rsum (fun r => if r ≤ A then 4*r else 0) R := by
    intro R
    apply rsum_mono
    intro r _ _
    unfold rowFarE
    split
    · next c =>
      have := hA r c.1 c.2
      have len : (evenRowMarks h r 0).length ≤ 4*r := by
        simp [evenRowMarks, ap]; omega
      simp [this]; omega
    · simp
  have closed : ∀ n, n ≤ A → rsum (fun r => if r ≤ A then 4*r else 0) n = farE n := by
    intro n hn
    induction n with
    | zero => simp [rsum, farE]
    | succ n ihn =>
      simp only [rsum, show n+1 ≤ A from hn, ite_true, ihn (by omega), farE]
      grind
  have mono : ∀ n, n ≤ A → farE n ≤ farE A := by
    intro n hn
    unfold farE
    have := Nat.mul_le_mul hn hn
    have h2 : 2*n*n = 2*(n*n) := Nat.mul_assoc 2 n n
    have h3 : 2*A*A = 2*(A*A) := Nat.mul_assoc 2 A A
    omega
  have tot : ∀ R, rsum (fun r => if r ≤ A then 4*r else 0) R ≤ farE A := by
    intro R
    induction R with
    | zero => simp [rsum, farE]
    | succ R ih =>
      by_cases c : R+1 ≤ A
      · rw [closed (R+1) c]; exact mono _ c
      · simp only [rsum, c, ite_false, Nat.zero_add]; exact ih
  exact Nat.le_trans (step _) (tot _)

/-- **Even rows**: the pair bound split into label families. -/
theorem rowsPair_le_famE (h d L₀W mW L₀A mA A : Nat) (hd : 0 < d)
    (hW : ∀ r, 1 ≤ r → r ≤ h → d + 3*h + 3 + 3*r < (L₀W + mW) * (4*h + 4 + 2*r) ∧
      (L₀W = 0 ∨ 3*h + 3 + 2*r + L₀W*(4*h + 5 + 2*r) ≤ d))
    (hA : ∀ r, 2 ≤ r → r ≤ h → d + 4*h + 4 + 3*r < (L₀A + mA) * (4*h + 2 + 2*r) ∧
      (L₀A = 0 ∨ L₀A*(4*h + 5 + 2*r) + 3*h + 3*r + 3 ≤ d))
    (hfar : ∀ r, 2 ≤ r → evenLen h (r-1) ≤ d → r ≤ A) :
    rowsPairBound true h d ≤ 4 + psum (fun v w => lsum (fun ℓ => FWE h d v w ℓ) L₀W mW) +
      psum (fun v w => lsum (fun σ => FAE h d v w σ) L₀A mA) + farE A := by
  simp only [rowsPairBound, ite_true, evenRowsBound_eq]
  rw [rsum_add, rsum_add]
  have w : rsum (fun r => rowWithinE h r d) h ≤
      psum (fun v w => lsum (fun ℓ => FWE h d v w ℓ) L₀W mW) := by
    refine Nat.le_trans (rsum_mono _ _ _ (fun r h1 h2 => rowWithinE_le h r d L₀W mW hd (by omega)
      (hW r h1 h2).1 (hW r h1 h2).2)) ?_
    rw [rsum_psum_lsum (fun r v w ℓ => labelW (eB h r v) (eS h r v) (eN r v) (eB h r w) (eS h r w)
      (eN r w) d ℓ)]
    exact Nat.le_refl _
  have a : rsum (fun r => rowAdjE h r d) h ≤
      psum (fun v w => lsum (fun σ => FAE h d v w σ) L₀A mA) := by
    refine Nat.le_trans (rsum_mono _ (fun r => psum (fun v w => lsum (fun σ =>
      labelA (eB h r v) (eS h r v) (eN r v) (evenLen h r + eB h (r-1) w) (eS h (r-1) w)
        (eN (r-1) w) d r σ) L₀A mA)) _ (fun r h1 h2 => ?_)) ?_
    · by_cases r2 : 2 ≤ r
      · exact rowAdjE_le h r d L₀A mA r2 (hA r r2 h2).1 (hA r r2 h2).2
      · simp [rowAdjE, r2]
    · rw [rsum_psum_lsum (fun r v w σ => labelA (eB h r v) (eS h r v) (eN r v)
        (evenLen h r + eB h (r-1) w) (eS h (r-1) w) (eN (r-1) w) d r σ)]
      exact Nat.le_refl _
  have f := rsum_farE h d A hfar
  omega

#print axioms rowsPair_le_famE

theorem spikeBound (C : Nat → Prop) [DecidablePred C] (g : Nat → Nat) (ρ R G : Nat)
    (uniq : ∀ r, 1 ≤ r → r ≤ R → C r → r = ρ) (bd : ρ ≤ R → g ρ ≤ G) :
    rsum (fun r => if C r then g r else 0) R ≤ G := by
  refine Nat.le_trans (rsum_single C g ρ R uniq) ?_
  split
  · next c => exact bd c.2.2
  · exact Nat.zero_le _

/-- As `spikeBound`, using that the pinned row is at least `1`. -/
theorem spikeBound1 (C : Nat → Prop) [DecidablePred C] (g : Nat → Nat) (ρ R G : Nat)
    (uniq : ∀ r, 1 ≤ r → r ≤ R → C r → r = ρ) (bd : 1 ≤ ρ → ρ ≤ R → g ρ ≤ G) :
    rsum (fun r => if C r then g r else 0) R ≤ G := by
  refine Nat.le_trans (rsum_single C g ρ R uniq) ?_
  split
  · next c => exact bd c.2.1 c.2.2
  · exact Nat.zero_le _

theorem rsum_zero_of_not (C : Nat → Prop) [DecidablePred C] (g : Nat → Nat) (R : Nat)
    (no : ∀ r, 1 ≤ r → r ≤ R → ¬ C r) : rsum (fun r => if C r then g r else 0) R = 0 := by
  have : rsum (fun r => if C r then g r else 0) R ≤ rsum (fun _ => 0) R :=
    rsum_mono _ _ R (fun r h1 h2 => by simp [no r h1 h2])
  rw [rsum_zero] at this; omega

theorem farBoundO (h d A : Nat) (hA : d < A * (4*h + 4)) :
    ∀ r, 2 ≤ r → oddLen h (r-1) ≤ d → r ≤ A := by
  intro r h1 hl
  apply Classical.byContradiction; intro c
  have m := Nat.mul_le_mul (show A ≤ r - 1 by omega) (show 4*h+4 ≤ 4*h+4+2*(r-1) by omega)
  unfold oddLen at hl
  omega

theorem farBoundE (h d A : Nat) (hA : d + h < A * (4*h + 5)) :
    ∀ r, 2 ≤ r → evenLen h (r-1) ≤ d → r ≤ A := by
  intro r h1 hl
  apply Classical.byContradiction; intro c
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  have e2 : q + 2 - 1 = q + 1 := by omega
  rw [e2] at hl
  simp only [evenLen, Nat.add_sub_cancel] at hl
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · subst h0; simp at hA
    · exact h0
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  have m := Nat.mul_le_mul (show a ≤ q by omega) (show 4*h+5 ≤ 4*h+5+2*(q+1) by omega)
  rw [Nat.add_mul, Nat.one_mul] at hA
  omega

theorem div_le_of (n k c : Nat) (hk : 0 < k) (h : n < (c+1) * k) : n / k ≤ c := by
  have := (Nat.div_lt_iff_lt_mul hk).mpr h
  omega

/-- Boundary allowance used by every band certificate. It dominates the
boundary terms of `rowsBound` (`t ≥ 2`) and those of the `t = 1` word. -/
def bnd (even : Bool) (h d : Nat) : Nat :=
  2*(d / cutoff even h) + 4*((d - cutoff even h) / (cutoff even h + 1)) + 4 +
    max 6 (if d % cutoff even h = 0 then (cutoff even h - 3) - d / cutoff even h else 0)

/-- A band certificate for `rowsPairBound + bnd` gives the `t ≥ 2` inequality. -/
theorem rowsBound_of_bnd (even : Bool) (h d : Nat) (hh : 1 ≤ h) (hd : cutoff even h ≤ d)
    (H : rowsPairBound even h d + bnd even h d + 1 < d) : rowsBound even h d + 1 < d := by
  have b := rowsBound_le even h d hh hd
  unfold bnd at H
  generalize d / cutoff even h = q at b H
  generalize (d - cutoff even h) / (cutoff even h + 1) = q' at b H
  generalize (if d % cutoff even h = 0 then (cutoff even h - 3) - q else 0) = B at b H
  omega

#print axioms rowsBound_of_bnd

end Golomb.AW
