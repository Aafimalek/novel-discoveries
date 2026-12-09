import RowFamilies

/-!
# Sums over rows

`rsum f R = f 1 + … + f R`. Row bounds from `RowFamilies` are summed here and
exchanged with the phase and label sums, and each family's row sum is bounded
by the length of an interval of rows or by a single row.
-/

namespace Golomb.AW
open Golomb

def rsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | R+1 => f (R+1) + rsum f R

theorem rsum_mono (f g : Nat → Nat) (R : Nat) (le : ∀ r, 1 ≤ r → r ≤ R → f r ≤ g r) :
    rsum f R ≤ rsum g R := by
  induction R with
  | zero => simp [rsum]
  | succ R ih =>
    simp only [rsum]
    have := le (R+1) (by omega) (by omega)
    have := ih (fun r h1 h2 => le r h1 (by omega))
    omega

theorem rsum_add (f g : Nat → Nat) (R : Nat) :
    rsum (fun r => f r + g r) R = rsum f R + rsum g R := by
  induction R with
  | zero => simp [rsum]
  | succ R ih => simp only [rsum, ih]; omega

theorem rsum_zero (R : Nat) : rsum (fun _ => 0) R = 0 := by
  induction R with
  | zero => rfl
  | succ R ih => simp [rsum, ih]

theorem rsum_lsum (F : Nat → Nat → Nat) (L₀ m R : Nat) :
    rsum (fun r => lsum (F r) L₀ m) R = lsum (fun ℓ => rsum (fun r => F r ℓ) R) L₀ m := by
  induction m with
  | zero => simp [lsum, rsum_zero]
  | succ m ih =>
    simp only [lsum]
    rw [rsum_add, ih]

theorem rsum_psum (F : Nat → Nat → Nat → Nat) (R : Nat) :
    rsum (fun r => psum (F r)) R = psum (fun v w => rsum (fun r => F r v w) R) := by
  simp only [psum, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  simp only [rsum_add, rsum_zero]

/-- Rows meeting a condition that confines them to `[lo, hi]`. -/
theorem rsum_interval (C : Nat → Prop) [DecidablePred C] (lo hi R : Nat)
    (conf : ∀ r, 1 ≤ r → r ≤ R → C r → lo ≤ r ∧ r ≤ hi) :
    rsum (fun r => if C r then 1 else 0) R ≤ hi + 1 - lo := by
  have strong : rsum (fun r => if C r then 1 else 0) R ≤ min hi R + 1 - lo := by
    induction R with
    | zero => simp [rsum]
    | succ R ih =>
      have ih' := ih (fun r h1 h2 hc => conf r h1 (by omega) hc)
      simp only [rsum]
      by_cases c : C (R+1)
      · have := conf (R+1) (by omega) (by omega) c
        simp only [c, ite_true]
        have e1 : min hi R = R := by omega
        have e2 : min hi (R+1) = R+1 := by omega
        rw [e1] at ih'; rw [e2]; omega
      · simp only [c, ite_false]
        have : min hi R ≤ min hi (R+1) := by omega
        omega
  have : min hi R ≤ hi := Nat.min_le_left _ _
  omega

/-- A condition met by at most one row `ρ`. -/
theorem rsum_single (C : Nat → Prop) [DecidablePred C] (g : Nat → Nat) (ρ R : Nat)
    (uniq : ∀ r, 1 ≤ r → r ≤ R → C r → r = ρ) :
    rsum (fun r => if C r then g r else 0) R ≤ (if C ρ ∧ 1 ≤ ρ ∧ ρ ≤ R then g ρ else 0) := by
  induction R with
  | zero => simp [rsum]
  | succ R ih =>
    simp only [rsum]
    by_cases c : C (R+1)
    · have e := uniq (R+1) (by omega) (by omega) c
      subst e
      have zero : rsum (fun r => if C r then g r else 0) R = 0 := by
        have : rsum (fun r => if C r then g r else 0) R ≤ rsum (fun _ => 0) R :=
          rsum_mono _ _ R (fun r h1 h2 => by
            by_cases cr : C r
            · have := uniq r h1 (by omega) cr; omega
            · simp [cr])
        rw [rsum_zero] at this; omega
      simp [c, zero]
    · have ih' := ih (fun r h1 h2 hc => uniq r h1 (by omega) hc)
      simp only [c, ite_false, Nat.zero_add]
      refine Nat.le_trans ih' ?_
      split <;> split <;> simp_all <;> omega

/-- Two families that can never both occur: their sum is at most the larger bound. -/
theorem rsum_exclusive (CA CB : Nat → Prop) [DecidablePred CA] [DecidablePred CB]
    (gA gB : Nat → Nat) (R GA GB : Nat)
    (bA : rsum (fun r => if CA r then gA r else 0) R ≤ GA)
    (bB : rsum (fun r => if CB r then gB r else 0) R ≤ GB)
    (excl : ∀ r r', 1 ≤ r → r ≤ R → 1 ≤ r' → r' ≤ R → CA r → CB r' → False) :
    rsum (fun r => if CA r then gA r else 0) R + rsum (fun r => if CB r then gB r else 0) R ≤
      max GA GB := by
  by_cases ex : ∃ r, 1 ≤ r ∧ r ≤ R ∧ CA r
  · obtain ⟨r, h1, h2, cr⟩ := ex
    have zero : rsum (fun r => if CB r then gB r else 0) R = 0 := by
      have : rsum (fun r => if CB r then gB r else 0) R ≤ rsum (fun _ => 0) R :=
        rsum_mono _ _ R (fun r' h1' h2' => by
          by_cases cb : CB r'
          · exact absurd (excl r r' h1 h2 h1' h2' cr cb) id
          · simp [cb])
      rw [rsum_zero] at this; omega
    rw [zero]; omega
  · have zero : rsum (fun r => if CA r then gA r else 0) R = 0 := by
      have : rsum (fun r => if CA r then gA r else 0) R ≤ rsum (fun _ => 0) R :=
        rsum_mono _ _ R (fun r h1 h2 => by
          by_cases ca : CA r
          · exact absurd ⟨r, h1, h2, ca⟩ ex
          · simp [ca])
      rw [rsum_zero] at this; omega
    rw [zero]; omega

/-- The row-by-row bound as `4` plus a row sum. -/
theorem oddRowsBound_eq (h d R : Nat) :
    oddRowsBound h d R = 4 + rsum (fun r => rowWithinO h r d + rowAdjO h r d + rowFarO h r d) R := by
  induction R with
  | zero => rfl
  | succ R ih => simp only [oddRowsBound, rsum, ih]; omega

theorem evenRowsBound_eq (h d R : Nat) :
    evenRowsBound h d R = 4 + rsum (fun r => rowWithinE h r d + rowAdjE h r d + rowFarE h r d) R := by
  induction R with
  | zero => rfl
  | succ R ih => simp only [evenRowsBound, rsum, ih]; omega

end Golomb.AW
