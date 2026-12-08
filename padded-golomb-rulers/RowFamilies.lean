import APCount

/-!
# Per-row family bounds

Inside odd row `r` the marks (relative to the row start) are the four
progressions `oP h r v`, `v < 4`; inside even row `r` they are `eP h r v`.
The pairs inside one row, and from one row into the next, split by phase pair
and by label.
-/

namespace Golomb.AW
open Golomb

/-- Sum of `f v v'` over the 16 phase pairs. -/
def psum (f : Nat → Nat → Nat) : Nat :=
  ((List.range 4).map (fun v => ((List.range 4).map (fun w => f v w)).sum)).sum

theorem psum_mono (f g : Nat → Nat → Nat) (le : ∀ v w, v < 4 → w < 4 → f v w ≤ g v w) :
    psum f ≤ psum g := by
  simp only [psum, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  have := le 0 0 (by omega) (by omega); have := le 0 1 (by omega) (by omega)
  have := le 0 2 (by omega) (by omega); have := le 0 3 (by omega) (by omega)
  have := le 1 0 (by omega) (by omega); have := le 1 1 (by omega) (by omega)
  have := le 1 2 (by omega) (by omega); have := le 1 3 (by omega) (by omega)
  have := le 2 0 (by omega) (by omega); have := le 2 1 (by omega) (by omega)
  have := le 2 2 (by omega) (by omega); have := le 2 3 (by omega) (by omega)
  have := le 3 0 (by omega) (by omega); have := le 3 1 (by omega) (by omega)
  have := le 3 2 (by omega) (by omega); have := le 3 3 (by omega) (by omega)
  omega

/-- `cross` of two four-part lists is at most the sum over the 16 pairs of parts. -/
theorem cross4 (A B : Nat → List Nat) (d : Nat) :
    cross (A 0 ++ A 1 ++ A 2 ++ A 3) (B 0 ++ B 1 ++ B 2 ++ B 3) d ≤
      psum (fun v w => cross (A v) (B w) d) := by
  simp only [psum, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
  simp only [cross_append_left]
  have r (X : List Nat) : cross X (B 0 ++ B 1 ++ B 2 ++ B 3) d ≤
      cross X (B 0) d + cross X (B 1) d + cross X (B 2) d + cross X (B 3) d := by
    have h1 := cross_append_right X (B 0 ++ B 1 ++ B 2) (B 3) d
    have h2 := cross_append_right X (B 0 ++ B 1) (B 2) d
    have h3 := cross_append_right X (B 0) (B 1) d
    omega
  have := r (A 0); have := r (A 1); have := r (A 2); have := r (A 3)
  omega

/-! ## Odd rows -/

def oB (h r : Nat) : Nat → Nat
  | 0 => h+1 | 1 => 2*h+2+r | 2 => 3*h+2+r | _ => 0
def oS (h r : Nat) : Nat → Nat
  | 0 => 4*h+4+2*r | 1 => 4*h+4+2*r | _ => 4*h+3+2*r
def oN (r : Nat) : Nat → Nat
  | 3 => r+1 | _ => r
def oP (h r v : Nat) : List Nat := ap (oB h r v) (oS h r v) (oN r v)

theorem oddRowMarks_phases (h r : Nat) :
    (oddRowMarks h r 0).Perm (oP h r 0 ++ oP h r 1 ++ oP h r 2 ++ oP h r 3) := by
  simp only [oddRowMarks, oP, oB, oS, oN, Nat.zero_add]
  apply List.perm_iff_count.mpr
  intro x
  simp only [List.count_append]
  omega

theorem four_cases (v : Nat) (hv : v < 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega

theorem oS_bounds (h r v : Nat) : 4*h+3+2*r ≤ oS h r v ∧ oS h r v ≤ 4*h+4+2*r := by
  match v with
  | 0 => simp [oS] | 1 => simp [oS] | 2 => simp [oS] | _+3 => simp [oS]

/-- Pairs inside odd row `r`, split by phase pair and label window `[L₀, L₀+m)`. -/
theorem rowWithinO_le (h r d L₀ m : Nat) (hd : 0 < d)
    (hL : d + 3*h + 3 + 2*r < (L₀ + m) * (4*h + 3 + 2*r))
    (hL₀ : L₀ = 0 ∨ 3*h + 2 + r + L₀*(4*h + 4 + 2*r) ≤ d) :
    rowWithinO h r d ≤ psum (fun v w => lsum (fun ℓ =>
      labelW (oB h r v) (oS h r v) (oN r v) (oB h r w) (oS h r w) (oN r w) d ℓ) L₀ m) := by
  unfold rowWithinO
  rw [cross_perm d (oddRowMarks_phases h r) (oddRowMarks_phases h r)]
  refine Nat.le_trans (cross4 (oP h r) (oP h r) d) (psum_mono _ _ ?_)
  intro v w hv hw
  have sw := oS_bounds h r w
  have k1 := Nat.mul_le_mul_left (L₀ + m) sw.1
  have k2 := Nat.mul_le_mul_left L₀ sw.2
  unfold oP
  rcases four_cases v hv with rfl | rfl | rfl | rfl <;>
  rcases four_cases w hw with rfl | rfl | rfl | rfl <;>
  · apply cross_within' <;> simp only [oB, oS, oN] at sw k1 k2 ⊢ <;> omega

#print axioms rowWithinO_le

theorem ap_map_shift (b s n x : Nat) : (ap b s n).map (· + x) = ap (x + b) s n := by
  rw [ap_shift]

/-- Pairs from odd row `r` into row `r-1`, split by phase pair and label window. -/
theorem rowAdjO_le (h r d L₀ m : Nat) (hr : 2 ≤ r)
    (hL : d + 3*h + 2 + r < (L₀ + m) * (4*h + 1 + 2*r))
    (hL₀ : L₀ = 0 ∨ L₀*(4*h + 4 + 2*r) + 4*h + 2 + 2*r ≤ d) :
    rowAdjO h r d ≤ psum (fun v w => lsum (fun σ =>
      labelA (oB h r v) (oS h r v) (oN r v) (oddLen h r + oB h (r-1) w) (oS h (r-1) w)
        (oN (r-1) w) d r σ) L₀ m) := by
  simp only [rowAdjO, hr, ite_true]
  have p2 : (oddRowMarks h (r-1) (oddLen h r)).Perm
      ((oP h (r-1) 0).map (· + oddLen h r) ++ (oP h (r-1) 1).map (· + oddLen h r) ++
        (oP h (r-1) 2).map (· + oddLen h r) ++ (oP h (r-1) 3).map (· + oddLen h r)) := by
    rw [oddRowMarks_shift]
    have := (oddRowMarks_phases h (r-1)).map (· + oddLen h r)
    simpa only [List.map_append] using this
  rw [cross_perm d (oddRowMarks_phases h r) p2]
  refine Nat.le_trans (cross4 (oP h r) (fun w => (oP h (r-1) w).map (· + oddLen h r)) d)
    (psum_mono _ _ ?_)
  intro v w hv hw
  have sv := oS_bounds h r v
  have sw := oS_bounds h (r-1) w
  have sw' : 4*h+1+2*r ≤ oS h (r-1) w := by have := sw.1; omega
  have k1 := Nat.mul_le_mul_left (L₀ + m) sw'
  have k2 := Nat.mul_le_mul_left L₀ sv.2
  have k3 := Nat.mul_le_mul_left r sv.2
  have k4 := Nat.mul_le_mul_left r sv.1
  have k5 : r*(4*h+4+2*r) = r*(4*h+3+2*r) + r := by
    rw [show 4*h+4+2*r = (4*h+3+2*r)+1 by omega, Nat.mul_succ]
  unfold oP
  simp only [ap_map_shift]
  rcases four_cases v hv with rfl | rfl | rfl | rfl <;>
  rcases four_cases w hw with rfl | rfl | rfl | rfl <;>
  · apply cross_adjacent (e := 0) (e' := 4*h+2+2*r) <;>
      simp only [oB, oS, oN, oddLen] at sv sw sw' k1 k2 k3 k4 k5 ⊢ <;> omega

#print axioms rowAdjO_le

/-! ## Even rows -/

def eB (h r : Nat) : Nat → Nat
  | 0 => 0 | 1 => h+1+r | 2 => 2*h+2+r | _ => 3*h+3+2*r
def eS (h r : Nat) : Nat → Nat
  | 0 => 4*h+5+2*r | 1 => 4*h+5+2*r | _ => 4*h+4+2*r
def eN (r : Nat) : Nat → Nat
  | 3 => r-1 | _ => r
def eP (h r v : Nat) : List Nat := ap (eB h r v) (eS h r v) (eN r v)

theorem evenRowMarks_phases (h r : Nat) :
    (evenRowMarks h r 0).Perm (eP h r 0 ++ eP h r 1 ++ eP h r 2 ++ eP h r 3) := by
  simp only [evenRowMarks, eP, eB, eS, eN, Nat.zero_add]
  exact List.Perm.refl _

theorem eS_bounds (h r v : Nat) : 4*h+4+2*r ≤ eS h r v ∧ eS h r v ≤ 4*h+5+2*r := by
  match v with
  | 0 => simp [eS] | 1 => simp [eS] | 2 => simp [eS] | _+3 => simp [eS]

theorem evenLen_eq (h r : Nat) (hr : 1 ≤ r) : evenLen h r + (h + 1 + r) = r*(4*h+5+2*r) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q+1 := ⟨r-1, by omega⟩
  simp only [evenLen, Nat.add_sub_cancel]
  rw [show 4*h+5+2*(q+1) = 4*h+7+2*q by omega, Nat.add_mul q 1 (4*h+7+2*q), Nat.one_mul]
  omega

/-- Pairs inside even row `r`. -/
theorem rowWithinE_le (h r d L₀ m : Nat) (hd : 0 < d) (hrh : r ≤ h+1)
    (hL : d + 3*h + 3 + 3*r < (L₀ + m) * (4*h + 4 + 2*r))
    (hL₀ : L₀ = 0 ∨ 3*h + 3 + 2*r + L₀*(4*h + 5 + 2*r) ≤ d) :
    rowWithinE h r d ≤ psum (fun v w => lsum (fun ℓ =>
      labelW (eB h r v) (eS h r v) (eN r v) (eB h r w) (eS h r w) (eN r w) d ℓ) L₀ m) := by
  unfold rowWithinE
  rw [cross_perm d (evenRowMarks_phases h r) (evenRowMarks_phases h r)]
  refine Nat.le_trans (cross4 (eP h r) (eP h r) d) (psum_mono _ _ ?_)
  intro v w hv hw
  have sw := eS_bounds h r w
  have k1 := Nat.mul_le_mul_left (L₀ + m) sw.1
  have k2 := Nat.mul_le_mul_left L₀ sw.2
  unfold eP
  rcases four_cases v hv with rfl | rfl | rfl | rfl <;>
  rcases four_cases w hw with rfl | rfl | rfl | rfl <;>
  · apply cross_within' <;> simp only [eB, eS, eN] at sw k1 k2 ⊢ <;> omega

/-- Pairs from even row `r` into row `r-1`. -/
theorem rowAdjE_le (h r d L₀ m : Nat) (hr : 2 ≤ r)
    (hL : d + 4*h + 4 + 3*r < (L₀ + m) * (4*h + 2 + 2*r))
    (hL₀ : L₀ = 0 ∨ L₀*(4*h + 5 + 2*r) + 3*h + 3*r + 3 ≤ d) :
    rowAdjE h r d ≤ psum (fun v w => lsum (fun σ =>
      labelA (eB h r v) (eS h r v) (eN r v) (evenLen h r + eB h (r-1) w) (eS h (r-1) w)
        (eN (r-1) w) d r σ) L₀ m) := by
  simp only [rowAdjE, hr, ite_true]
  have p2 : (evenRowMarks h (r-1) (evenLen h r)).Perm
      ((eP h (r-1) 0).map (· + evenLen h r) ++ (eP h (r-1) 1).map (· + evenLen h r) ++
        (eP h (r-1) 2).map (· + evenLen h r) ++ (eP h (r-1) 3).map (· + evenLen h r)) := by
    rw [evenRowMarks_shift]
    have := (evenRowMarks_phases h (r-1)).map (· + evenLen h r)
    simpa only [List.map_append] using this
  rw [cross_perm d (evenRowMarks_phases h r) p2]
  refine Nat.le_trans (cross4 (eP h r) (fun w => (eP h (r-1) w).map (· + evenLen h r)) d)
    (psum_mono _ _ ?_)
  intro v w hv hw
  have sv := eS_bounds h r v
  have sw := eS_bounds h (r-1) w
  have sw' : 4*h+2+2*r ≤ eS h (r-1) w := by have := sw.1; omega
  have sw'' : eS h (r-1) w ≤ 4*h+3+2*r := by have := sw.2; omega
  have k1 := Nat.mul_le_mul_left (L₀ + m) sw'
  have k2 := Nat.mul_le_mul_left L₀ sv.2
  have k3 := Nat.mul_le_mul_left r sv.2
  have k4 := Nat.mul_le_mul_left r sv.1
  have k5 : r*(4*h+5+2*r) = r*(4*h+4+2*r) + r := by
    rw [show 4*h+5+2*r = (4*h+4+2*r)+1 by omega, Nat.mul_succ]
  have kL := evenLen_eq h r (by omega)
  unfold eP
  simp only [ap_map_shift]
  rcases four_cases v hv with rfl | rfl | rfl | rfl <;>
  rcases four_cases w hw with rfl | rfl | rfl | rfl <;>
  · apply cross_adjacent (e := h+1+r) (e' := 3*h+3*r+3) <;>
      simp only [eB, eS, eN] at sv sw sw' sw'' k1 k2 k3 k4 k5 kL ⊢ <;> omega

#print axioms rowWithinE_le
#print axioms rowAdjE_le

end Golomb.AW
