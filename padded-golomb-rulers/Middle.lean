import Uniform

/-!
# The middle-distance inequality, split into bands

`MiddleBound` (in `Uniform.lean`) asks for `burden w d + 1 < d` on the literal
cut word for every `3h < d ≤ 2b`. This module splits the range at `5h` and
at `b + 2k`, proves the top band, and states the other two as propositions.
-/

namespace Golomb

open AW

/-- In a strictly increasing list, if more than `i` entries lie below `d`,
then the entry at index `i` lies below `d`. -/
theorem sorted_below (l : List Nat) (sorted : l.Pairwise (· < ·)) (d i : Nat)
    (hi : i < (l.countP (fun x => decide (x < d)))) :
    ∃ hl : i < l.length, l[i] < d := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    obtain ⟨hx, hs⟩ := List.pairwise_cons.mp sorted
    by_cases xd : x < d
    · cases i with
      | zero => exact ⟨by simp, by simpa using xd⟩
      | succ i =>
        have : i < l.countP (fun x => decide (x < d)) := by
          rw [List.countP_cons] at hi; simp [xd] at hi; omega
        obtain ⟨hl, lt⟩ := ih hs i this
        exact ⟨by simp; omega, by simpa using lt⟩
    · have zero : l.countP (fun x => decide (x < d)) = 0 := by
        rw [List.countP_eq_zero]; intro y hy; have := hx y hy; simp; omega
      rw [List.countP_cons, zero] at hi; simp [xd] at hi

/-- Holes within distance `d` of the left end, from two-gap spacing `T`. -/
theorem leftPacking (l : List Nat) (sorted : l.Pairwise (· < ·)) (T d : Nat) (hT : 0 < T)
    (two : ∀ i (hi : i+2 < l.length), l[i]+T ≤ l[i+2]) :
    l.countP (fun x => decide (x < d)) ≤ 2*((d-1)/T) + 2 := by
  apply Classical.byContradiction
  intro big
  obtain ⟨m, hm⟩ : ∃ m, m = (d-1)/T + 1 := ⟨_, rfl⟩
  obtain ⟨hl, lt⟩ := sorted_below l sorted d (2*m) (by omega)
  have pack := manyGaps l T two 0 m (by simpa using hl)
  have e : l[0+2*m] = l[2*m] := by simp
  rw [e] at pack
  have mt : m*T = (d-1)/T*T + T := by rw [hm, Nat.succ_mul]
  have := Nat.lt_div_mul_add (a := d-1) hT
  omega

theorem countP_disjoint (l : List Nat) (p q : Nat → Bool)
    (dis : ∀ x ∈ l, ¬ (p x = true ∧ q x = true)) :
    l.countP p + l.countP q ≤ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h := ih (fun y hy => dis y (by simp [hy]))
    have hx := dis x (by simp)
    simp only [List.countP_cons, List.length_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

theorem slots_double (q : Nat) : 2 * slots q + q = q*q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [slots, Nat.succ_mul, Nat.mul_succ]; omega

theorem bSize (k t : Nat) (hk : 2 ≤ k) (ht : t ≤ k-1) : 2*(slots (k-1) + t) ≤ k*(k-1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have := slots_double j
  have e : (j+1)*j = j*j + j := Nat.succ_mul j j
  simp only [Nat.add_sub_cancel] at *
  omega

theorem divBound (k B d : Nat) (hk : 2 ≤ k) (hB : 2*B ≤ k*(k-1)) (hd : d ≤ 2*B) :
    (d-1)/(k+1) ≤ k-2 := by
  have lt : (d-1)/(k+1) < k-1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : k*(k-1) < (k-1)*(k+1) + 1 := by
      rw [Nat.mul_comm k (k-1), Nat.mul_add, Nat.mul_one]
      omega
    have : 1 ≤ (k-1)*(k+1) := Nat.mul_pos (by omega) (by omega)
    omega
  omega

/-- **Proved band.** Large distances: pairs and right-end holes are disjoint. -/
theorem highBand (even : Bool) (h t d : Nat) (hh : 16 ≤ h) (ht0 : 0 < t)
    (htk : t < cutoff even h)
    (lo : (slots (cutoff even h - 1) + t) + 2*cutoff even h ≤ d)
    (hi : d ≤ 2*(slots (cutoff even h - 1) + t)) :
    burden (witnessWord even h t) d + 1 < d := by
  let w := witnessWord even h t
  let k := cutoff even h
  have hk : 2*h+1 ≤ k := by unfold k cutoff; split <;> omega
  have runLen := (scheduleSizes even h t (by omega)).1
  have holesLen := literalHoleCount even h t
  have ne : w ≠ [] := by
    have sz := literalWitnessSizes even h t (by omega) ht0
    intro e; have := sz.2.2.1; simp [w, e] at this
  have cert := word_eq_certificate w ne
  have inside : ∀ x ∈ holes w, x < w.length - 1 + 1 := by
    intro x hx; have := holes_lt w x hx; omega
  have sb := sparseBurden_eq (w.length-1) d (holes w) (holes_nodup w) inside
  rw [← cert] at sb
  change burden w d + 1 < d
  rw [sb]
  unfold sparseBurden
  -- pairs and right-end holes never share a left endpoint
  have dis := countP_disjoint (holes w) (fun x => (holes w).contains (x+d))
    (fun x => decide (w.length - 1 + 1 - d ≤ x)) (by
      intro x _ ⟨p, q⟩
      have := holes_lt w (x+d) (List.contains_iff_mem.mp p)
      simp at q; omega)
  -- left-end holes, by two-gap spacing
  have sorted : (holes w).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have left := leftPacking (holes w) sorted (k+1) d (by omega)
    (by have := literalHoleSpacing even h t (by omega) ht0; exact this)
  have dv := divBound k (slots (k-1) + t) d (by omega) (bSize k t (by omega) (by omega)) hi
  rw [holesLen, runLen] at dis
  simp only [k] at *
  omega

#print axioms highBand

/-- `MiddleBound` restricted to `3h < d < b + 2k` (the band `b + 2k ≤ d ≤ 2b`
is `highBand`). Proved as `AW.midBound` in `MidProof.lean`. -/
def MidBound : Prop :=
  ∀ (even : Bool) (h t d : Nat), 16 ≤ h → 0 < t → t < cutoff even h →
    3*h < d → d < (slots (cutoff even h - 1) + t) + 2*cutoff even h →
      burden (witnessWord even h t) d + 1 < d

theorem middleBound_of (Mid : MidBound) : MiddleBound := by
  intro even h t d hh ht0 htk lo hi
  by_cases top : (slots (cutoff even h - 1) + t) + 2*cutoff even h ≤ d
  · exact highBand even h t d hh ht0 htk top hi
  · exact Mid even h t d hh ht0 htk lo (by omega)

#print axioms middleBound_of

end Golomb
