module

public import Mathlib.FieldTheory.Finite.Basic

public section

/-! Simultaneous odd composite complements to powers of two (OEIS A401106). -/
namespace CompositePartners

/-- Fix a seed power and a positive period divisible by the totient of the seed
difference. Every later exponent in the progression has a composite complement. -/
theorem progression {c k T : ℕ} (hc : Odd c) (hk : 0 < k)
    (hgap : c + 1 < 2 ^ k) (hT : 0 < T)
    (hperiod : (2 ^ k - c).totient ∣ T) (j : ℕ) :
    ∃ d : ℕ, c < d ∧ 1 < d ∧ Odd d ∧ ¬ Nat.Prime d ∧
      (2 ^ k - c) ∣ d ∧ c + d = 2 ^ (k + T * (j + 1)) := by
  let m := 2 ^ k - c
  have hm : 1 < m := by dsimp [m]; omega
  obtain ⟨a, ha⟩ := hc
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hs : 2 ^ (l + 1) = 2 ^ l * 2 := pow_succ _ _
  have hmOdd : Odd m := by
    rw [Nat.odd_iff]
    dsimp [m]
    omega
  obtain ⟨s, hsT⟩ := hperiod
  have he : 2 ^ (T * (j + 1)) ≡ 1 [MOD m] := by
    have h := (Nat.ModEq.pow_totient hmOdd.coprime_two_left).pow (s * (j + 1))
    simpa only [← pow_mul, one_pow, hsT, Nat.mul_assoc, m] using h
  let P := 2 ^ (l + 1 + T * (j + 1))
  have hP : P = 2 ^ (l + 1) * 2 ^ (T * (j + 1)) := pow_add _ _ _
  have hpos : 0 < T * (j + 1) := Nat.mul_pos hT (by omega)
  have hscale : 2 ≤ 2 ^ (T * (j + 1)) := by
    have h : T * (j + 1) < 2 ^ (T * (j + 1)) := Nat.lt_two_pow_self
    omega
  have hlarge : 2 ^ (l + 1) * 2 ≤ P := by
    rw [hP]
    exact Nat.mul_le_mul_left _ hscale
  have hcong : P ≡ 2 ^ (l + 1) [MOD m] := by
    simpa only [hP, Nat.mul_one] using he.mul_left (2 ^ (l + 1))
  have hseed : c ≡ 2 ^ (l + 1) [MOD m] :=
    (Nat.modEq_iff_dvd' (by omega)).2 (dvd_refl m)
  have hdvd : m ∣ P - c :=
    (Nat.modEq_iff_dvd' (by omega)).1 (hseed.trans hcong.symm)
  have hproper : m < P - c := by dsimp [m]; omega
  have hPeven : P % 2 = 0 := by simp [hP, hs, Nat.mul_mod]
  refine ⟨P - c, by omega, by omega, Nat.odd_iff.mpr (by omega), ?_, hdvd, by change c + (P - c) = P; omega⟩
  intro hp
  rcases hp.eq_one_or_self_of_dvd m hdvd with h | h <;> omega

/-- The factorial is one explicit period that works for every odd shift in range. -/
theorem simultaneous {k : ℕ} (hk : 0 < k) (j c : ℕ) (hc : Odd c)
    (hgap : c + 1 < 2 ^ k) :
    ∃ d : ℕ, c < d ∧ 1 < d ∧ Odd d ∧ ¬ Nat.Prime d ∧
      (2 ^ k - c) ∣ d ∧ c + d = 2 ^ (k + (2 ^ k).factorial * (j + 1)) := by
  apply progression hc hk hgap (Nat.factorial_pos _) _ j
  exact Nat.dvd_factorial (Nat.totient_pos.mpr (by omega))
    ((Nat.totient_le _).trans (Nat.sub_le _ _))

/-- The occurrence question in the comments to A401106, with a strictly larger partner. -/
theorem sada (c : ℕ) (hc : Odd c) (_hone : 1 < c) (_hcomp : ¬ Nat.Prime c) :
    ∃ d n : ℕ, c < d ∧ 1 < d ∧ Odd d ∧ ¬ Nat.Prime d ∧ c + d = 2 ^ n := by
  obtain ⟨d, hlt, h1, ho, hp, _, he⟩ :=
    simultaneous (k := c + 1) (by omega) 0 c hc Nat.lt_two_pow_self
  exact ⟨d, _, hlt, h1, ho, hp, he⟩

end CompositePartners

#print axioms CompositePartners.progression
#print axioms CompositePartners.simultaneous
#print axioms CompositePartners.sada
