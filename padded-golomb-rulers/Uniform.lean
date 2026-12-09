import Short

/-!
# The uniform construction for b ≥ 497

This module connects the literal rotated AW prefix `AW.witnessWord` to the
two optimization conclusions. Everything about the word (length, number of
marks, endpoints, number of holes, total span and two-gap spacing) is proved
here or in `Schedule`/`Spacing`. The two distance inequalities are stated as
propositions and enter `uniformAt`/`uniformOptima` as explicit hypotheses:
`ShortBound`, proved in `Short.lean` (`shortBound` below), and `MiddleBound`,
proved as `middleBound_of AW.midBound` (`Middle.lean`, `MidProof.lean`).
`Problem4.lean` discharges both.
-/

namespace Golomb

/-- `level b = (q,t)` with `b = slots q + t` and `0 < t ≤ q` once `b > 0`.
In the paper's notation `q = k-1`, where `k` is the cutoff. -/
def level : Nat → Nat × Nat
  | 0 => (1, 0)
  | b+1 =>
    let p := level b
    if p.2 = p.1 then (p.1+1, 1) else (p.1, p.2+1)

theorem level_inv (b : Nat) :
    b = slots (level b).1 + (level b).2 ∧ (level b).2 ≤ (level b).1 ∧ 1 ≤ (level b).1 ∧
      (0 < b → 0 < (level b).2) := by
  induction b with
  | zero => simp [level, slots]
  | succ b ih =>
    obtain ⟨e, le, one, _⟩ := ih
    simp only [level]
    split
    · simp only [slots]; omega
    · simp only; omega

/-- The threshold from Problem 4: `g₀(b) = weight q + q t - b`, except `g₀(1) = 1`.
`weight q + q t` is the sum of the `b` cheapest run lengths. -/
def g0 (b : Nat) : Nat := max 1 (weight (level b).1 + (level b).1 * (level b).2 - b)

/-- Both parts of Problem 4 at a given b and threshold g. -/
def Optima (b g : Nat) : Prop :=
  IsThreshold b g ∧ IsMinDiameter (g-1) (g-1+b) (g+2*b-2)

open AW in
/-- Short distances on the literal cut word (Lemma 3 of the paper); proved as `shortBound`. -/
def ShortBound : Prop :=
  ∀ (even : Bool) (h t d : Nat), 16 ≤ h → 0 < t → t < cutoff even h →
    0 < d → d ≤ 3*h → burden (witnessWord even h t) d < d

open AW in
/-- **Middle and long distances** on the literal cut word (proved as
`middleBound_of AW.midBound`), with
the extra unit of slack used by the deletion step. Here
`slots (cutoff even h - 1) + t` is the parameter `b`. -/
def MiddleBound : Prop :=
  ∀ (even : Bool) (h t d : Nat), 16 ≤ h → 0 < t → t < cutoff even h →
    3*h < d → d ≤ 2*(slots (cutoff even h - 1) + t) →
      burden (witnessWord even h t) d + 1 < d

theorem slots_mono {a c : Nat} (h : a ≤ c) : slots a ≤ slots c := by
  induction c with
  | zero => simp_all
  | succ c ih =>
    by_cases e : a = c+1
    · subst e; exact Nat.le_refl _
    · have := ih (by omega); simp only [slots]; omega

theorem slots_le_weight (q : Nat) : slots q ≤ weight q := by
  induction q with
  | zero => decide
  | succ q ih =>
    simp only [slots, weight]
    have : q ≤ q*q := by cases q <;> simp [Nat.succ_mul]
    omega

theorem slots_add_le (q : Nat) : slots q + q ≤ q*q := by
  induction q with
  | zero => decide
  | succ q ih =>
    simp only [slots, Nat.succ_mul, Nat.mul_succ]
    omega

/-- `q * slots q ≤ 2 * weight q`: the average run length is at least `q/2`. -/
theorem half_mass (q : Nat) : q * slots q ≤ 2 * weight q := by
  induction q with
  | zero => decide
  | succ q ih =>
    have s := slots_add_le q
    simp only [slots, weight, Nat.succ_mul, Nat.mul_add, Nat.mul_succ] at *
    omega

theorem getElem?_zero_of_head? {w : List Bool} {x : Bool} (h : w.head? = some x) :
    w[0]? = some x := by
  cases w <;> simp_all

theorem getElem?_last_of_getLast? {w : List Bool} {x : Bool} (h : w.getLast? = some x) :
    w[w.length-1]? = some x := by
  rw [List.getLast?_eq_getElem?] at h; exact h

open AW in
/-- The uniform construction proves both optima at every `q ≥ 32`, i.e. `b ≥ 497`,
given the two distance inequalities. -/
theorem uniformAt (S : ShortBound) (Mid : MiddleBound) (q t : Nat)
    (hq : 32 ≤ q) (ht0 : 0 < t) (htq : t ≤ q) :
    Optima (slots q + t) (weight q + q*t - (slots q + t)) := by
  let even := decide (q % 2 = 1)
  let h := q/2
  have hk : cutoff even h = q+1 := by
    unfold cutoff; by_cases p : q % 2 = 1 <;> simp [even, h, p] <;> omega
  have hh : 16 ≤ h := by omega
  let w := witnessWord even h t
  let b := slots q + t
  have sizes : w.count true = weight q + q*t ∧ w.length+1 = w.count true + b ∧
      w.head? = some true ∧ w.getLast? = some true := by
    have := literalWitnessSizes even h t (by omega) ht0
    rw [hk, Nat.add_sub_cancel] at this
    exact this
  obtain ⟨marks, width, head, last⟩ := sizes
  have holesLen := literalHoleCount even h t
  have runLen : (runLengths even h t).length = slots q + t := by
    have := (scheduleSizes even h t (by omega)).1
    rw [hk, Nat.add_sub_cancel] at this
    exact this
  have ws := slots_le_weight q
  have big : b + 1 ≤ weight q + q*t := by
    have : 2*t ≤ q*t := Nat.mul_le_mul_right t (by omega)
    omega
  let g := weight q + q*t - b - 1
  let M := w.length - 1
  have wpos : 1 ≤ w.length := by omega
  have span : h*(b-1) ≤ w.length+1 := by
    have m1 : 2*h ≤ q := by omega
    have m2 : (2*h)*(b-1) ≤ q*(b-1) := Nat.mul_le_mul_right _ m1
    have m3 : q*(b-1) ≤ q*slots q + q*t := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have m4 := half_mass q
    have m5 : (2*h)*(b-1) = 2*(h*(b-1)) := by rw [Nat.mul_assoc]
    omega
  have result := optimaOfSpacedConstruction w g b q t h (q+1) M hh
    (by have := slots_mono (show 32 ≤ q from hq); simp [slots] at this; omega)
    (by omega) rfl (by omega) (by omega) (by omega)
    ⟨getElem?_zero_of_head? head, by
      have := getElem?_last_of_getLast? last; simpa [M] using this⟩
    (by omega)
    (by rw [holesLen, runLen])
    span
    (by have := literalHoleSpacing even h t (by omega) ht0; rw [hk] at this; exact this)
    (fun d pos hd _ => S even h t d hh ht0 (by omega) pos hd)
    (fun d lo hi => Mid even h t d hh ht0 (by omega) lo (by rw [hk, Nat.add_sub_cancel]; exact hi))
  have e1 : weight q + q*t - b = g+1 := by omega
  have e2 : g+1+2*b-2 = M := by omega
  show IsThreshold b (weight q + q*t - b) ∧ _
  rw [e1, Nat.add_sub_cancel, e2]
  exact result

/-- The uniform half of both parts of Problem 4, for every `b ≥ 497`. -/
theorem uniformOptima (S : ShortBound) (Mid : MiddleBound) (b : Nat) (hb : 497 ≤ b) :
    Optima b (g0 b) := by
  obtain ⟨e, le, _, pos⟩ := level_inv b
  have tpos := pos (by omega)
  have hq : 32 ≤ (level b).1 := by
    apply Classical.byContradiction; intro small
    have := slots_mono (show (level b).1 + 1 ≤ 32 by omega)
    simp only [slots] at this
    have : slots 32 = 496 := by decide
    omega
  have res := uniformAt S Mid (level b).1 (level b).2 hq tpos le
  rw [← e] at res
  have ws := slots_le_weight (level b).1
  have : 2*(level b).2 ≤ (level b).1*(level b).2 := Nat.mul_le_mul_right _ (by omega)
  have g1 : g0 b = weight (level b).1 + (level b).1*(level b).2 - b := by
    unfold g0; omega
  rw [g1]; exact res

/-- `ShortBound` holds: proved in `Short.lean`. -/
theorem shortBound : ShortBound := AW.shortBoundProof

#print axioms shortBound
#print axioms uniformOptima

end Golomb
