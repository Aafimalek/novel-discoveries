module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality

public section
namespace CompositePartners

/-- An odd composite complement is distinct, positive, and adds to the target power. -/
@[expose] def Covers (B e : ℕ) : Prop :=
  ∀ c ≤ B, c % 2 = 1 → 1 < c → ¬ Nat.Prime c →
    let d := 2 ^ e - c
    1 < d ∧ d ≠ c ∧ d % 2 = 1 ∧ ¬ Nat.Prime d ∧ c + d = 2 ^ e

abbrev Covers64 := Covers 64

theorem covers31 : Covers64 31 := by
  intro c hc ho h1 hcomp
  interval_cases c <;> norm_num at ho <;> norm_num at h1 <;> norm_num at hcomp <;> norm_num

private theorem bad_prime {e c : ℕ} (hc : c ≤ 64) (ho : c % 2 = 1) (h1 : 1 < c)
    (hcomp : ¬ Nat.Prime c) (hp : Nat.Prime (2 ^ e - c)) : ¬ Covers64 e :=
  fun h ↦ (h c hc ho h1 hcomp).2.2.2.1 hp

private theorem first_seven {e : ℕ} (he : e ≤ 6) : ¬ Covers64 e := by
  intro h
  have h1 := (h 63 (by decide) (by decide) (by decide) (by norm_num)).1
  interval_cases e <;> norm_num at h1

/-- For each remaining exponent a Lucas certificate proves a prime complement. -/
private theorem failures {e : ℕ} (lo : 7 ≤ e) (hi : e ≤ 30) : ¬ Covers64 e := by
  interval_cases e
  · apply bad_prime (c := 15) (by decide) (by decide) (by decide) (by norm_num)
    norm_num
  · apply bad_prime (c := 15) (by decide) (by decide) (by decide) (by norm_num)
    norm_num
  · apply bad_prime (c := 9) (by decide) (by decide) (by decide) (by norm_num)
    norm_num
  · apply bad_prime (c := 15) (by decide) (by decide) (by decide) (by norm_num)
    norm_num
  · apply bad_prime (c := 9) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 1019] }])
  · apply bad_prime (c := 39) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2, 3, 13] }])
  · apply bad_prime (c := 21) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 5, 19, 43] }])
  · apply bad_prime (c := 15) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 3, 11, 31] }])
  · apply bad_prime (c := 49) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 3, 7, 19, 41] }])
  · apply bad_prime (c := 15) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 17, primeFactors := [2, 3, 5, 7, 13] }])
  · apply bad_prime (c := 9) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2, 19, 3449] },
      .lucas { root := 3, primeFactors := [2, 431] }])
  · apply bad_prime (c := 33) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 13, primeFactors := [2, 3, 5, 8737] },
      .lucas { root := 5, primeFactors := [2, 3, 7, 13] }])
  · apply bad_prime (c := 27) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 5, 11, 2383] },
      .lucas { root := 5, primeFactors := [2, 3, 397] }])
  · apply bad_prime (c := 27) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 3, 59, 1481] },
      .lucas { root := 3, primeFactors := [2, 5, 37] }])
  · apply bad_prime (c := 9) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2, 1048571] },
      .lucas { root := 2, primeFactors := [2, 5, 23, 47, 97] }])
  · apply bad_prime (c := 27) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2, 3, 193, 1811] },
      .lucas { root := 6, primeFactors := [2, 5, 181] }])
  · apply bad_prime (c := 15) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 524287] },
      .lucas { root := 3, primeFactors := [2, 3, 7, 19, 73] }])
  · apply bad_prime (c := 33) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 3, 223, 12539] },
      .lucas { root := 2, primeFactors := [2, 6269] },
      .lucas { root := 2, primeFactors := [2, 1567] },
      .lucas { root := 3, primeFactors := [2, 3, 29] }])
  · apply bad_prime (c := 39) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 29, 61, 2371] },
      .lucas { root := 2, primeFactors := [2, 3, 5, 79] }])
  · apply bad_prime (c := 27) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2, 3, 19, 294337] },
      .lucas { root := 5, primeFactors := [2, 3, 7, 73] }])
  · apply bad_prime (c := 39) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 11, 101, 15101] },
      .lucas { root := 2, primeFactors := [2, 5, 151] }])
  · apply bad_prime (c := 57) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 3, 7, 11, 581029] },
      .lucas { root := 6, primeFactors := [2, 3, 7, 6917] },
      .lucas { root := 2, primeFactors := [2, 7, 13, 19] }])
  · apply bad_prime (c := 33) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 19, primeFactors := [2, 19, 14128181] },
      .lucas { root := 3, primeFactors := [2, 5, 11, 149, 431] }])
  · apply bad_prime (c := 35) (by decide) (by decide) (by decide) (by norm_num)
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 7, 2341, 16381] },
      .lucas { root := 7, primeFactors := [2, 3, 5, 13] },
      .lucas { root := 2, primeFactors := [2, 3, 5, 7, 13] }])

theorem least_exponent_64 : IsLeast {e | Covers64 e} 31 := by
  refine ⟨covers31, ?_⟩
  intro e he
  by_contra! h
  by_cases hsmall : e ≤ 6
  · exact first_seven hsmall he
  · exact failures (by omega) (by omega) he

end CompositePartners

#print axioms CompositePartners.least_exponent_64
