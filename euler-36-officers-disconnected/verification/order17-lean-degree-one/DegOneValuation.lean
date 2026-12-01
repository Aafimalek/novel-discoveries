import DegOneNormal

/-!
# Degree one at size 17: the common numbered valuation

The word, pair and degree-threshold bits of an actual design (`designNumeric`),
extended by the states of six exact counters:

* the archived first-projection counter (exactly 17 of the 36 pairs `(0,1)` used;
  grids at 9073 and 9396), and
* one minimum-one degree-excess counter per group `g`: among the 30 thresholds
  `freq (g,a) ≥ d` (`a = 0..5`, `d = 2..6`, label-major) exactly 11 hold, because
  `∑ₐ (freq (g,a) - 1) = 17 - 6`.  Grids at `9887 + 418 g` (11×19) and
  `9887 + 418 g + 209` (19×11).

The support/saturation prefix is installed on top, as in the archived base.
-/

set_option maxHeartbeats 400000

namespace LatinGap.PairEncoding.DegreeOne
open LatinGap LatinGap.PairEncoding Finset
open scoped BigOperators

structure GridSpec where
  base : ℕ
  rows : ℕ
  cols : ℕ

def grid (q : Fin 10) : GridSpec :=
  match q.val with
  | 0 => ⟨9073, 17, 19⟩
  | 1 => ⟨9396, 19, 17⟩
  | 2 => ⟨9887, 11, 19⟩
  | 3 => ⟨10096, 19, 11⟩
  | 4 => ⟨10305, 11, 19⟩
  | 5 => ⟨10514, 19, 11⟩
  | 6 => ⟨10723, 11, 19⟩
  | 7 => ⟨10932, 19, 11⟩
  | 8 => ⟨11141, 11, 19⟩
  | _ => ⟨11350, 19, 11⟩

def gridEnd (q : Fin 10) : ℕ := (grid q).base + (grid q).rows * (grid q).cols

def occupies (q : Fin 10) (i : ℕ) : Prop := (grid q).base ≤ i ∧ i < gridEnd q

theorem gridDisjoint : ∀ i j : Fin 10, i ≠ j →
    (gridEnd i ≤ (grid j).base ∨ gridEnd j ≤ (grid i).base) := by decide

theorem gridAvoidsInputs : ∀ q : Fin 10,
    9072 < (grid q).base ∧ (gridEnd q ≤ 9719 ∨ 9886 < (grid q).base) := by decide

theorem gridRows : ∀ q : Fin 10, 2 ≤ (grid q).rows := by decide

theorem occupies_unique {p q : Fin 10} {i : ℕ} (a : occupies p i) (b : occupies q i) : p = q := by
  by_contra ne
  have e := gridDisjoint p q ne
  unfold occupies at a b
  omega

noncomputable def install (states : Fin 10 → ℕ → ℕ → Bool) (v : ℕ → Bool) (i : ℕ) : Bool := by
  classical
  exact if h : ∃ q : Fin 10, occupies q i then
    let q := Classical.choose h
    stateAtSequentialSlot (grid q).cols (states q) (i - (grid q).base)
  else v i

theorem install_preserves (states : Fin 10 → ℕ → ℕ → Bool) (v : ℕ → Bool) (i : ℕ)
    (hi : i ≤ 9072 ∨ (9719 ≤ i ∧ i ≤ 9886)) : install states v i = v i := by
  have H : ¬ ∃ q : Fin 10, occupies q i := by
    rintro ⟨q, h⟩
    have ht := gridAvoidsInputs q
    unfold occupies at h
    omega
  simp [install, H]

theorem install_reads (states : Fin 10 → ℕ → ℕ → Bool) (v : ℕ → Bool) (q : Fin 10) (r j : ℕ)
    (hr : r < (grid q).rows) (hj : j < (grid q).cols) :
    numericCounterState (install states v) (grid q).base (grid q).cols r j = states q r j := by
  let i := numericStateNumber (grid q).base (grid q).cols r j
  have hs := sequentialSlot_inRange (grid q).rows (grid q).cols r j (gridRows q) hr hj
  have ow : occupies q i := by
    unfold occupies gridEnd
    dsimp [i, numericStateNumber]
    omega
  have he : ∃ k : Fin 10, occupies k i := ⟨q, ow⟩
  have kEq := occupies_unique (Classical.choose_spec he) ow
  change install states v i = states q r j
  unfold install
  rw [dite_eq_left he, kEq]
  dsimp [i, numericStateNumber]
  rw [Nat.add_sub_cancel_left]
  exact stateAtSequentialSlot_correct _ _ _ hj _

/-! ## The minimum-one degree-excess counter -/

def excessId (g : Coord) (i : ℕ) : ℕ :=
  degreeThresholdNumber g ⟨(i / 5) % 6, by omega⟩ ⟨2 + i % 5, by omega⟩

def excessBlock (g : Coord) : List (List ℤ) :=
  numericSequentialBlock 11 19 (9887 + 418 * g.val) (excessId g) false ++
  numericSequentialBlock 19 11 (9887 + 418 * g.val + 209) (excessId g) true

def excessLevel (k : Fin 5) : Fin 7 := ⟨2 + k.val, by have := k.isLt; omega⟩

theorem count_thresholds (deg : ℕ) (lower : 1 ≤ deg) (upper : deg ≤ 6) :
    (∑ k : Fin 5, (if 2 + k.val ≤ deg then 1 else 0 : ℕ)) = deg - 1 := by
  interval_cases deg <;> decide

theorem excess_sum {D : Design 6} (lin : Linear D) (size : D.card = 17) (g : Coord)
    (pos : ∀ a : Fin 6, 1 ≤ freq D (g, a)) :
    (∑ a : Fin 6, ∑ k : Fin 5, (if 2 + k.val ≤ freq D (g, a) then 1 else 0 : ℕ)) = 11 := by
  have row (a : Fin 6) := count_thresholds (freq D (g, a)) (pos a)
    (geometry_freq_at_most_six D lin g a)
  simp_rw [row]
  have co : ∀ a : Fin 6, (freq D (g, a) - 1) + 1 = freq D (g, a) :=
    fun a => Nat.sub_add_cancel (pos a)
  have eq : ∑ a : Fin 6, ((freq D (g, a) - 1) + 1) = ∑ a : Fin 6, freq D (g, a) :=
    Finset.sum_congr rfl (fun a _ => co a)
  rw [sum_add_distrib, sum_freq, size] at eq
  simp at eq
  omega

theorem excessId_at_prod (v : ℕ → Bool) (g : Coord) (p : Fin 6 × Fin 5) :
    v (excessId g (finProdFinEquiv p : Fin 30).val) =
      v (degreeThresholdNumber g p.1 (excessLevel p.2)) := by
  have h₁ := p.1.isLt
  have h₂ := p.2.isLt
  have labelEq : (⟨((p.2.val + 5 * p.1.val) / 5) % 6, by omega⟩ : Fin 6) = p.1 :=
    Fin.ext (by dsimp; omega)
  have threshEq : (⟨2 + (p.2.val + 5 * p.1.val) % 5, by omega⟩ : Fin 7) = excessLevel p.2 :=
    Fin.ext (by dsimp [excessLevel]; omega)
  change v (degreeThresholdNumber g ⟨((p.2.val + 5 * p.1.val) / 5) % 6, _⟩
      ⟨2 + (p.2.val + 5 * p.1.val) % 5, _⟩) = _
  rw [labelEq, threshEq]

theorem excess_prefixOnes {D : Design 6} (lin : Linear D) (size : D.card = 17) (g : Coord)
    (pos : ∀ a : Fin 6, 1 ≤ freq D (g, a)) (v : ℕ → Bool)
    (hdeg : ∀ a : Fin 6, ∀ k : Fin 7,
      v (degreeThresholdNumber g a k) = decide (k.val ≤ freq D (g, a))) :
    prefixOnes (fun i => v (excessId g i)) 30 = 11 := by
  rw [prefixOnes_as_sum_fin]
  calc
    (∑ i : Fin 30, (if v (excessId g i.val) then 1 else 0 : ℕ)) =
        ∑ p : Fin 6 × Fin 5, (if 2 + p.2.val ≤ freq D (g, p.1) then 1 else 0 : ℕ) := by
      symm
      apply Fintype.sum_equiv (finProdFinEquiv : (Fin 6 × Fin 5) ≃ Fin 30)
      intro p
      rw [excessId_at_prod v g p, hdeg]
      by_cases h : 2 + p.2.val ≤ freq D (g, p.1) <;> simp [excessLevel, h]
    _ = 11 := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      exact excess_sum lin size g pos

/-! ## Assembly -/

private theorem literal_allowed {Q : ℕ → Prop} (id : ℕ) (sign : Bool)
    (pos : 0 < id) (allowed : Q id) : Q (literal id sign).natAbs := by
  rw [(literal_spec pos sign).2.1]
  exact allowed

private theorem hold_of_agreement (v w : ℕ → Bool) (c : List ℤ)
    (agree : ∀ l ∈ c, w l.natAbs = v l.natAbs)
    (h : NumberedHolds v c) : NumberedHolds w c := by
  obtain ⟨l, hl, h0, he⟩ := h
  exact ⟨l, hl, h0, (agree l hl).trans he⟩

private theorem projection_variables :
    ∀ c ∈ archiveProjectionCountBlock, ∀ l ∈ c, l.natAbs ≤ 1512 ∨ 9073 ≤ l.natAbs := by
  intro c h
  rcases List.mem_append.mp h with hc | hc
  · refine numericSequentialBlock_variables 17 19 9073 projectionCounterId false (by decide)
      (by decide) (fun i _ => by unfold projectionCounterId; omega)
      (fun i => i ≤ 1512 ∨ 9073 ≤ i) ?_ ?_ c hc
    · intro i hi; left; unfold projectionCounterId; omega
    · intro r hr j hj; right; unfold numericStateNumber; omega
  · refine numericSequentialBlock_variables 19 17 9396 projectionCounterId true (by decide)
      (by decide) (fun i _ => by unfold projectionCounterId; omega)
      (fun i => i ≤ 1512 ∨ 9073 ≤ i) ?_ ?_ c hc
    · intro i hi; left; unfold projectionCounterId; omega
    · intro r hr j hj; right; unfold numericStateNumber; omega

private theorem excess_variables (g : Coord) :
    ∀ c ∈ excessBlock g, ∀ l ∈ c, l.natAbs ≤ 1512 ∨ 9073 ≤ l.natAbs := by
  have lo (i : ℕ) : 9719 ≤ excessId g i := (degreeThresholdNumber_bounds _ _ _).1
  intro c h
  rcases List.mem_append.mp h with hc | hc
  · refine numericSequentialBlock_variables 11 19 (9887 + 418 * g.val) (excessId g)
      false (by omega) (by omega) (fun i _ => by have := lo i; omega)
      (fun i => i ≤ 1512 ∨ 9073 ≤ i) ?_ ?_ c hc
    · intro i _; right; have := lo i; omega
    · intro r hr j hj; right; unfold numericStateNumber; omega
  · refine numericSequentialBlock_variables 19 11 (9887 + 418 * g.val + 209) (excessId g)
      true (by omega) (by omega) (fun i _ => by have := lo i; omega)
      (fun i => i ≤ 1512 ∨ 9073 ≤ i) ?_ ?_ c hc
    · intro i _; right; have := lo i; omega
    · intro r hr j hj; right; unfold numericStateNumber; omega

def zeroKey (g : Coord) : Fin 10 := ⟨2 + 2 * g.val, by have := g.isLt; omega⟩
def oneKey (g : Coord) : Fin 10 := ⟨3 + 2 * g.val, by have := g.isLt; omega⟩

theorem zeroSpec (g : Coord) : grid (zeroKey g) = ⟨9887 + 418 * g.val, 11, 19⟩ := by
  fin_cases g <;> rfl

theorem oneSpec (g : Coord) : grid (oneKey g) = ⟨9887 + 418 * g.val + 209, 19, 11⟩ := by
  fin_cases g <;> rfl

def witnesses (zP sP : ℕ → ℕ → Bool) (zE sE : Coord → ℕ → ℕ → Bool) (q : Fin 10) :
    ℕ → ℕ → Bool :=
  match q.val with
  | 0 => zP | 1 => sP
  | 2 => zE 0 | 3 => sE 0
  | 4 => zE 1 | 5 => sE 1
  | 6 => zE 2 | 7 => sE 2
  | 8 => zE 3 | _ => sE 3

theorem witnesses_zero (zP sP : ℕ → ℕ → Bool) (zE sE : Coord → ℕ → ℕ → Bool) (g : Coord) :
    witnesses zP sP zE sE (zeroKey g) = zE g := by fin_cases g <;> rfl

theorem witnesses_one (zP sP : ℕ → ℕ → Bool) (zE sE : Coord → ℕ → ℕ → Bool) (g : Coord) :
    witnesses zP sP zE sE (oneKey g) = sE g := by fin_cases g <;> rfl

/-- The common numbered valuation of a size-17 design of minimum frequency one. -/
theorem common_model {G : Design 6} (lin : Linear G) (sat : Saturated G) (size : G.card = 17)
    (pos : ∀ x : Label 6, 1 ≤ freq G x) :
    ∃ v : ℕ → Bool, (∀ x : Var 6, v (varNumber x) = (encode G).eval x) ∧
      (∀ (g : Coord) (a : Fin 6) (d : Fin 7),
        v (degreeThresholdNumber g a d) = decide (d.val ≤ freq G (g, a))) ∧
      (∀ c ∈ archivedSupportPrefix, NumberedHolds v c) ∧
      (∀ c ∈ archiveProjectionCountBlock, NumberedHolds v c) ∧
      (∀ g : Coord, ∀ c ∈ excessBlock g, NumberedHolds v c) := by
  let v := designNumeric G
  have hpair (p : PairKey 6) : v (pairNumber p) = (encode G).pair p :=
    designNumeric_core G (.pair p)
  have hdeg := designNumeric_degree G
  obtain ⟨zP, sP, hzp, hsp⟩ := (projection_seventeen_counter_iff _).mpr
    (geometry_first_projection_prefixOnes G lin size v hpair)
  have hex (g : Coord) := (sequentialExact_iff 19 11 (by decide) (by decide)
    (fun i => v (excessId g i))).mpr (excess_prefixOnes lin size g (fun a => pos (g, a)) v (hdeg g))
  choose zE sE hE using hex
  let states := witnesses zP sP zE sE
  let u := install states v
  have keepU (i : ℕ) (hi : i ≤ 9072 ∨ (9719 ≤ i ∧ i ≤ 9886)) : u i = v i :=
    install_preserves states v i hi
  have inputP (i : ℕ) (hi : i < 36) : u (projectionCounterId i) = v (projectionCounterId i) := by
    apply keepU; left; dsimp [projectionCounterId]; omega
  have inputE (g : Coord) (i : ℕ) : u (excessId g i) = v (excessId g i) :=
    keepU _ (Or.inr (degreeThresholdNumber_bounds _ _ _))
  have posP (i : ℕ) : 0 < projectionCounterId i := by dsimp [projectionCounterId]; omega
  have posE (g : Coord) (i : ℕ) : 0 < excessId g i := by
    have b : 9719 ≤ excessId g i := (degreeThresholdNumber_bounds _ _ _).1
    omega
  have projU : ∀ c ∈ archiveProjectionCountBlock, NumberedHolds u c := by
    intro c hc
    rcases List.mem_append.mp hc with mz | ms
    · refine numericSequentialBlock_holds 17 19 9073 projectionCounterId false u (by decide)
        (fun i _ => posP i) ?_ c mz
      refine sequentialBound_of_local_agreement 17 19 (by decide) _ _ _ _ ?_ ?_ hzp
      · intro i hi
        exact congrArg (fun b : Bool => !b) (inputP i hi).symm
      · intro r hr j hj
        symm
        exact install_reads states v 0 r j hr hj
    · refine numericSequentialBlock_holds 19 17 9396 projectionCounterId true u (by decide)
        (fun i _ => posP i) ?_ c ms
      refine sequentialBound_of_local_agreement 19 17 (by decide) _ _ _ _ ?_ ?_ hsp
      · intro i hi
        exact (inputP i hi).symm
      · intro r hr j hj
        symm
        exact install_reads states v 1 r j hr hj
  have excU : ∀ g : Coord, ∀ c ∈ excessBlock g, NumberedHolds u c := by
    intro g c hc
    rcases List.mem_append.mp hc with mz | ms
    · refine numericSequentialBlock_holds 11 19 (9887 + 418 * g.val) (excessId g) false u
        (by omega) (fun i _ => posE g i) ?_ c mz
      refine sequentialBound_of_local_agreement 11 19 (by decide) _ _ _ _ ?_ ?_ (hE g).1
      · intro i _
        exact congrArg (fun b : Bool => !b) (inputE g i).symm
      · intro r hr j hj
        symm
        have re := install_reads states v (zeroKey g) r j
          (by simpa [zeroSpec] using hr) (by simpa [zeroSpec] using hj)
        rw [zeroSpec] at re
        rw [re]
        exact congrFun (congrFun (witnesses_zero zP sP zE sE g) r) j
    · refine numericSequentialBlock_holds 19 11 (9887 + 418 * g.val + 209) (excessId g) true u
        (by omega) (fun i _ => posE g i) ?_ c ms
      refine sequentialBound_of_local_agreement 19 11 (by decide) _ _ _ _ ?_ ?_ (hE g).2
      · intro i _
        exact (inputE g i).symm
      · intro r hr j hj
        symm
        have re := install_reads states v (oneKey g) r j
          (by simpa [oneSpec] using hr) (by simpa [oneSpec] using hj)
        rw [oneSpec] at re
        rw [re]
        exact congrFun (congrFun (witnesses_one zP sP zE sE g) r) j
  have huWord (w : Word 6) : u (wordNumber w) = (encode G).select w :=
    (keepU _ (Or.inl (by have := (wordNumber_bounds w).2; omega))).trans (designNumeric_core G (.word w))
  have huPair (p : PairKey 6) : u (pairNumber p) = (encode G).pair p :=
    (keepU _ (Or.inl (by have := (pairNumber_bounds p).2; omega))).trans (hpair p)
  obtain ⟨w, keepW, hPrefix⟩ := geometry_satisfies_archived_support_prefix G lin sat u huWord huPair
  refine ⟨w, ?_, ?_, hPrefix, ?_, ?_⟩
  · intro x
    have hb := varNumber_le_1512 x
    exact (keepW _ (Or.inl hb)).trans ((keepU _ (Or.inl (by omega))).trans (designNumeric_core G x))
  · intro g a d
    have hb := degreeThresholdNumber_bounds g a d
    exact (keepW _ (Or.inr (by omega))).trans ((keepU _ (Or.inr hb)).trans (hdeg g a d))
  · intro c hc
    exact hold_of_agreement u w c (fun l hl => keepW _ (projection_variables c hc l hl)) (projU c hc)
  · intro g c hc
    exact hold_of_agreement u w c (fun l hl => keepW _ (excess_variables g c hc l hl)) (excU g c hc)

#print axioms excess_prefixOnes
#print axioms common_model

end LatinGap.PairEncoding.DegreeOne
