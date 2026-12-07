module

public import SmallestPower
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Order.Lattice.Nat

public section
namespace CompositePartners

theorem restrict {A B e : ℕ} (h : A ≤ B) (hc : Covers B e) : Covers A e :=
  fun c hA ↦ hc c (hA.trans h)

/-- LCM of the positive integers through n. -/
def span (n : ℕ) := (Finset.Icc 1 n).lcm id

private theorem into_span {a n : ℕ} (ha : 0 < a) (hn : a ≤ n) : a ∣ span n :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨ha,hn⟩)

def bound (B : ℕ) := 1 + 2 * span ((B-3)/2)

/-- All odd composites through B have partners at this one explicit exponent. -/
theorem covers_bound {B : ℕ} (hB : 9 ≤ B) : Covers B (bound B) := by
  let H := (B-3)/2
  let L := span H
  have hL : 0 < L := by simp [L,span, Nat.pos_iff_ne_zero]
  have hHL : H ≤ L := Nat.le_of_dvd hL (into_span (by dsimp [H]; omega) le_rfl)
  have he : bound B = 1 + 2*L := rfl
  have hbig : 2*B < 2^(bound B) := by
    let n := bound B - 2
    have hn : bound B = n+2 := by dsimp [n]; omega
    have hpow : n < 2^n := Nat.lt_two_pow_self
    rw [hn, pow_add]
    norm_num
    dsimp [H] at hHL
    omega
  intro c hc ho h1 hp
  have h3 : c ≠ 3 := by rintro rfl; exact hp (by decide)
  have hc5 : 5 ≤ c := by omega
  let m := c-2
  have hm : 2 < m := by dsimp [m]; omega
  have hom : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  obtain ⟨a,ha⟩ := Nat.totient_even hm
  have hpos := Nat.totient_pos.mpr (by omega : 0 < m)
  have hlt := Nat.totient_lt m (by omega)
  rw [ha] at hlt
  have haH : a ≤ H := by dsimp [H]; dsimp [m] at hlt; omega
  obtain ⟨t,ht⟩ := into_span (by omega : 0 < a) haH
  have hperiod : 2*L = m.totient * t := by change 2*span H = _; rw [ht,ha]; ring
  have hz := (Nat.ModEq.pow_totient hom.coprime_two_left).pow t
  have hpow : 2^(bound B) ≡ 2 [MOD m] := by
    rw [he, pow_add, hperiod, pow_mul]
    simpa using hz.mul_left 2
  have hseed : 2 ≡ c [MOD m] := (Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl m)
  have hd : m ∣ 2^(bound B)-c := (hseed.symm.trans hpow.symm).dvd'
  have hproper : m < 2^(bound B)-c := by dsimp [m]; omega
  have heven : 2^(bound B) % 2 = 0 := by simp [he, pow_add]
  refine ⟨by omega, by omega, by omega, ?_, by omega⟩
  intro p
  rcases p.eq_one_or_self_of_dvd m hd with h | h <;> omega

/-- An odd multiple of three occurs within five of the cutoff. Its partner is at least nine. -/
theorem lower {B e : ℕ} (hB : 9 ≤ B) (h : Covers B e) : B + 4 ≤ 2^e := by
  let q := (B-9)/6
  let c := 6*q+9
  have hc : c ≤ B := by dsimp [c,q]; omega
  have hp : ¬Nat.Prime c := by
    intro p
    have hd : 3 ∣ c := ⟨2*q+3, by dsimp [c]; ring⟩
    rcases p.eq_one_or_self_of_dvd 3 hd with h | h <;> dsimp [c] at * <;> omega
  obtain ⟨h1,_,ho,hn,hs⟩ := h c hc (by dsimp [c]; omega) (by dsimp [c]; omega) hp
  have h3 : 2^e-c ≠ 3 := fun he ↦ hn (he ▸ (by decide : Nat.Prime 3))
  have h5 : 2^e-c ≠ 5 := fun he ↦ hn (he ▸ (by decide : Nat.Prime 5))
  have h7 : 2^e-c ≠ 7 := fun he ↦ hn (he ▸ (by decide : Nat.Prime 7))
  have h9 : 9 ≤ 2^e-c := by omega
  dsimp [c,q] at hs h9
  omega

/-- The minimum exists, and is squeezed between the two explicit bounds. -/
theorem bounds_on_minimum {B : ℕ} (hB : 9 ≤ B) :
    ∃ e, IsLeast {n | Covers B n} e ∧ e ≤ bound B ∧ B + 4 ≤ 2^e := by
  classical
  have h : ∃ n, Covers B n := ⟨_, covers_bound hB⟩
  exact ⟨Nat.find h, ⟨Nat.find_spec h, fun _ hn ↦ Nat.find_min' h hn⟩,
    Nat.find_min' h (covers_bound hB), lower hB (Nat.find_spec h)⟩

end CompositePartners

#print axioms CompositePartners.bounds_on_minimum
