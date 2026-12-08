import MidCover
import SmallChecks0
import SmallChecks1
import SmallChecks2
import SmallChecks3
import SmallChecks4
import SmallChecks5
import SmallChecks6
import SmallChecks7

/-!
# `MidBound`, proved

* `16 ≤ h ≤ 59`: the kernel checks `smallCheck` (`SmallChecks*.lean`) give
  exact pair counts; `burden_t2` and `burden_t1` turn them into the
  inequality for every terminal count `t`.
* `h ≥ 60`: the band chains `coverO`/`coverE` (band and line certificates up
  to `264 h`, the symbolic bound `crude*` beyond) bound `rowsPairBound + bnd`;
  `rowsBound_of_bnd` (`t ≥ 2`) and `t1_of_bnd` (`t = 1`) finish.
-/

namespace Golomb.AW
open Golomb

theorem rowsOf_pos (even : Bool) (h : Nat) (hh : 1 ≤ h) : ∀ g ∈ rowsOf even h, 2 ≤ g := by
  intro g hg
  have := cutPos even h 2 hh g (by rw [cutWord_t2 even h 2 (by omega)]; simp [hg])
  exact this.1

theorem rowsOf_length (even : Bool) (h : Nat) (hh : 1 ≤ h) :
    (rowsOf even h).length = slots (cutoff even h - 1) := by
  have s := (scheduleSizes even h 2 hh).1
  simp only [runLengths, List.length_map, cutWord_t2 even h 2 (by omega)] at s
  simp at s
  omega

theorem sum_ge_two_mul (l : List Nat) (hl : ∀ g ∈ l, 2 ≤ g) : 2 * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.length_cons, List.sum_cons]
    have := hl g (by simp)
    have := ih (fun x hx => hl x (by simp [hx]))
    omega

theorem slots_succ_eq (q : Nat) : slots (q+1) = slots q + q := rfl

/-- The rows part is long enough for every middle distance. -/
theorem rowsLen_big (even : Bool) (h : Nat) (hh : 16 ≤ h) :
    slots (cutoff even h) + 2 * cutoff even h ≤ rowsLen even h + cutoff even h := by
  have p := sum_ge_two_mul _ (rowsOf_pos even h (by omega))
  rw [rowsOf_length even h (by omega)] at p
  unfold rowsLen
  obtain ⟨q, hq⟩ : ∃ q, cutoff even h = q + 1 := ⟨cutoff even h - 1, by unfold cutoff; split <;> omega⟩
  have hq2 : 32 ≤ q := by unfold cutoff at hq; split at hq <;> omega
  rw [hq] at p ⊢
  rw [slots_succ_eq]
  simp only [Nat.add_sub_cancel] at p
  have sd := slots_double q
  have : 6*q ≤ q*q := Nat.mul_le_mul_right q (by omega)
  omega

/-- **Intermediate heights**, from a kernel check. -/
theorem small_ok (even : Bool) (h : Nat) (hh : 16 ≤ h) (hc : smallCheck even h = true)
    (t d : Nat) (ht0 : 0 < t) (htk : t < cutoff even h) (lo : 3*h < d)
    (hi : d < (slots (cutoff even h - 1) + t) + 2*cutoff even h) :
    burden (witnessWord even h t) d + 1 < d := by
  unfold smallCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨hDW, hk⟩, hall⟩ := hc
  have sk : slots (cutoff even h) = slots (cutoff even h - 1) + (cutoff even h - 1) := by
    obtain ⟨q, hq⟩ : ∃ q, cutoff even h = q + 1 := ⟨cutoff even h - 1, by unfold cutoff; split <;> omega⟩
    rw [hq, slots_succ_eq, Nat.add_sub_cancel]
  have one := hall (d - 3*h - 1) (by omega)
  rw [show 3*h + 1 + (d - 3*h - 1) = d by omega,
    pairCount_eq _ _ _ (fun g hg => by have := rowsOf_pos even h (by omega) g hg; omega) hDW (by omega)]
    at one
  obtain ⟨c2, c1⟩ := one
  change Cut.count (rowsMarks even h) d + _ + _ + _ + _ + 1 < d at c2
  change Cut.count (rowsMarks even h) d + _ + 1 < d at c1
  by_cases t1 : t = 1
  · subst t1
    have b := burden_t1 even h d (by omega)
    generalize (d-1)/(cutoff even h + 1) = q at b c1
    omega
  · have b := burden_t2 even h t d (by omega) (by omega) htk (by unfold rowsLen; omega)
    have tt := termTerm even h d (by omega)
    have lt := leftTerm even h d (by omega) (by omega)
    have rt := rightTerm even h d (by omega) (by omega)
    unfold rowsBound at b
    generalize d / cutoff even h = q at b c2 tt
    generalize (d - cutoff even h) / (cutoff even h + 1) = q' at c2 lt rt
    generalize (if d % cutoff even h = 0 then (cutoff even h - 3) - q else 0) = B at b c2
    omega

#print axioms small_ok

/-- **Large heights**, from the band chains. -/
theorem midLarge (even : Bool) (h t d : Nat) (hh : 60 ≤ h) (ht0 : 0 < t) (htk : t < cutoff even h)
    (lo : 3*h < d) (hi : d < (slots (cutoff even h - 1) + t) + 2*cutoff even h) :
    burden (witnessWord even h t) d + 1 < d := by
  have sd := slots_double (cutoff even h - 1)
  have H : rowsPairBound even h d + bnd even h d + 1 < d := by
    cases even
    · simp only [cutoff, Bool.false_eq_true, ite_false, Nat.add_zero] at sd htk hi
      rw [show 2*h+1-1 = 2*h by omega] at sd hi
      have e1 : 2*h*(2*h) = 4*(h*h) := by grind
      have e2 : (2*h+2)*(2*h+3) = 4*(h*h) + 10*h + 6 := by grind
      exact coverO h d hh lo (by omega)
    · simp only [cutoff, ite_true] at sd htk hi
      rw [show 2*h+1+1-1 = 2*h+1 by omega] at sd hi
      have e1 : (2*h+1)*(2*h+1) = 4*(h*h) + 4*h + 1 := by grind
      have e2 : (2*h+3)*(2*h+4) = 4*(h*h) + 14*h + 12 := by grind
      exact coverE h d hh lo (by omega)
  have kd : cutoff even h ≤ d := by unfold cutoff; split <;> omega
  by_cases t1 : t = 1
  · subst t1; exact t1_of_bnd even h d (by omega) kd H
  · have big := rowsLen_big even h (by omega)
    have sk : slots (cutoff even h) = slots (cutoff even h - 1) + (cutoff even h - 1) := by
      obtain ⟨q, hq⟩ : ∃ q, cutoff even h = q + 1 := ⟨cutoff even h - 1, by unfold cutoff; split <;> omega⟩
      rw [hq, slots_succ_eq, Nat.add_sub_cancel]
    have b := burden_t2 even h t d (by omega) (by omega) htk (by omega)
    have r := rowsBound_of_bnd even h d (by omega) kd H
    omega

#print axioms midLarge

theorem smallChecksO (h : Nat) (h1 : 16 ≤ h) (h2 : h ≤ 59) : smallCheck false h = true := by
  have : h = 16 ∨ h = 17 ∨ h = 18 ∨ h = 19 ∨ h = 20 ∨ h = 21 ∨ h = 22 ∨ h = 23 ∨ h = 24 ∨ h = 25 ∨ h = 26 ∨ h = 27 ∨ h = 28 ∨ h = 29 ∨ h = 30 ∨ h = 31 ∨ h = 32 ∨ h = 33 ∨ h = 34 ∨ h = 35 ∨ h = 36 ∨ h = 37 ∨ h = 38 ∨ h = 39 ∨ h = 40 ∨ h = 41 ∨ h = 42 ∨ h = 43 ∨ h = 44 ∨ h = 45 ∨ h = 46 ∨ h = 47 ∨ h = 48 ∨ h = 49 ∨ h = 50 ∨ h = 51 ∨ h = 52 ∨ h = 53 ∨ h = 54 ∨ h = 55 ∨ h = 56 ∨ h = 57 ∨ h = 58 ∨ h = 59 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scO16
  · exact scO17
  · exact scO18
  · exact scO19
  · exact scO20
  · exact scO21
  · exact scO22
  · exact scO23
  · exact scO24
  · exact scO25
  · exact scO26
  · exact scO27
  · exact scO28
  · exact scO29
  · exact scO30
  · exact scO31
  · exact scO32
  · exact scO33
  · exact scO34
  · exact scO35
  · exact scO36
  · exact scO37
  · exact scO38
  · exact scO39
  · exact scO40
  · exact scO41
  · exact scO42
  · exact scO43
  · exact scO44
  · exact scO45
  · exact scO46
  · exact scO47
  · exact scO48
  · exact scO49
  · exact scO50
  · exact scO51
  · exact scO52
  · exact scO53
  · exact scO54
  · exact scO55
  · exact scO56
  · exact scO57
  · exact scO58
  · exact scO59

theorem smallChecksE (h : Nat) (h1 : 16 ≤ h) (h2 : h ≤ 59) : smallCheck true h = true := by
  have : h = 16 ∨ h = 17 ∨ h = 18 ∨ h = 19 ∨ h = 20 ∨ h = 21 ∨ h = 22 ∨ h = 23 ∨ h = 24 ∨ h = 25 ∨ h = 26 ∨ h = 27 ∨ h = 28 ∨ h = 29 ∨ h = 30 ∨ h = 31 ∨ h = 32 ∨ h = 33 ∨ h = 34 ∨ h = 35 ∨ h = 36 ∨ h = 37 ∨ h = 38 ∨ h = 39 ∨ h = 40 ∨ h = 41 ∨ h = 42 ∨ h = 43 ∨ h = 44 ∨ h = 45 ∨ h = 46 ∨ h = 47 ∨ h = 48 ∨ h = 49 ∨ h = 50 ∨ h = 51 ∨ h = 52 ∨ h = 53 ∨ h = 54 ∨ h = 55 ∨ h = 56 ∨ h = 57 ∨ h = 58 ∨ h = 59 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scE16
  · exact scE17
  · exact scE18
  · exact scE19
  · exact scE20
  · exact scE21
  · exact scE22
  · exact scE23
  · exact scE24
  · exact scE25
  · exact scE26
  · exact scE27
  · exact scE28
  · exact scE29
  · exact scE30
  · exact scE31
  · exact scE32
  · exact scE33
  · exact scE34
  · exact scE35
  · exact scE36
  · exact scE37
  · exact scE38
  · exact scE39
  · exact scE40
  · exact scE41
  · exact scE42
  · exact scE43
  · exact scE44
  · exact scE45
  · exact scE46
  · exact scE47
  · exact scE48
  · exact scE49
  · exact scE50
  · exact scE51
  · exact scE52
  · exact scE53
  · exact scE54
  · exact scE55
  · exact scE56
  · exact scE57
  · exact scE58
  · exact scE59

/-- **The middle-distance inequality**, with no hypotheses. -/
theorem midBound : MidBound := by
  intro even h t d hh ht0 htk lo hi
  by_cases large : 60 ≤ h
  · exact midLarge even h t d large ht0 htk lo hi
  · have hc : smallCheck even h = true := by
      cases even
      · exact smallChecksO h hh (by omega)
      · exact smallChecksE h hh (by omega)
    exact small_ok even h hh hc t d ht0 htk lo hi

#print axioms midBound

end Golomb.AW
