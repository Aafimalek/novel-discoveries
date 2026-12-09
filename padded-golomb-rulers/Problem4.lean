import FiniteBase
import Sets
import Middle
import MidProof

/-!
# Gupta–O'Bryant, Problem 4 (arXiv:2605.14229, §7, item 4)

`IsMinDiameter g n M` says `G(g,n) = M`: some ruler with `n` marks, both
endpoints present and every positive distance occurring at most `g` times
has diameter `M`, and none has smaller diameter (`Deletion.lean`).

* Part 1: `g₀(b) = min {g ≥ 1 : G(g, g+b) = g+2b-2}` equals `g0 b`.
* Part 2: `G(g₀(b)-1, g₀(b)-1+b) = g₀(b)+2b-2` for every `b ≥ 3`
  (for `b ≤ 2` one has `g₀(b)-1 = 0`, outside the problem).

Both parts are proved **unconditionally for every b ≥ 1**. For `b ≤ 496`
the finite base checks explicit certificates. For `b ≥ 497` the literal
rotated AW construction is used: the short distances `d ≤ 3h` (`shortBound`,
`Short.lean`), the long distances `b + 2k ≤ d ≤ 2b` (`highBand`,
`Middle.lean`) and the middle distances (`midBound`, `MidProof.lean`) are all
proved. `problem4_of` and `problem4_sets_of` keep the earlier form that takes
`MidBound` as a hypothesis.
-/

namespace Golomb

theorem minDiam_of_atUnit {b g : Nat} (hb : 1 ≤ b) (h : AtUnitDiameter b g) :
    IsMinDiameter g (g+b) (g+2*b-2) := by
  obtain ⟨_, M, w, e, r⟩ := h
  refine ⟨⟨w, by rwa [show g+2*b-2 = M by omega]⟩, ?_⟩
  rintro m v ⟨len, _, _, cnt, ad⟩
  have := unitLower v g b ad cnt
  omega

theorem atUnit_of_minDiam {b g : Nat} (hb : 1 ≤ b) (hg : 0 < g)
    (h : IsMinDiameter g (g+b) (g+2*b-2)) : AtUnitDiameter b g :=
  ⟨hg, g+2*b-2, h.1.choose, by omega, h.1.choose_spec⟩

/-- Restating `IsThreshold` as the literal minimum in Problem 4. -/
theorem threshold_iff {b g : Nat} (hb : 1 ≤ b) (h : IsThreshold b g) :
    0 < g ∧ IsMinDiameter g (g+b) (g+2*b-2) ∧
      ∀ c, 0 < c → IsMinDiameter c (c+b) (c+2*b-2) → g ≤ c :=
  ⟨h.1.1, minDiam_of_atUnit hb h.1,
   fun c hc hm => h.2 c (atUnit_of_minDiam hb hc hm)⟩

/-- Both parts at a fixed b, from the threshold data. -/
def Answer (b : Nat) : Prop :=
  (0 < g0 b ∧ IsMinDiameter (g0 b) (g0 b + b) (g0 b + 2*b - 2) ∧
    ∀ g, 0 < g → IsMinDiameter g (g+b) (g+2*b-2) → g0 b ≤ g) ∧
  (3 ≤ b → 0 < g0 b - 1 ∧
    IsMinDiameter (g0 b - 1) (g0 b - 1 + b) (g0 b + 2*b - 2))

theorem answer_of_optima {b : Nat} (hb : 3 ≤ b) (two : 2 ≤ g0 b)
    (h : Optima b (g0 b)) : Answer b :=
  ⟨threshold_iff (by omega) h.1, fun _ => ⟨by omega, h.2⟩⟩

theorem g0_ge_two (b : Nat) (hb : 3 ≤ b) : 2 ≤ g0 b := by
  by_cases e : b = 3
  · subst e; decide
  obtain ⟨eq, le, _, pos⟩ := level_inv b
  have tpos := pos (by omega)
  have hq : 3 ≤ (level b).1 := by
    apply Classical.byContradiction; intro small
    have := slots_mono (show (level b).1 + 1 ≤ 3 by omega)
    simp only [slots] at this
    omega
  have ws := slots_le_weight (level b).1
  have : 3*(level b).2 ≤ (level b).1*(level b).2 := Nat.mul_le_mul_right _ hq
  unfold g0; omega

/-- The closed form reproduces the first twelve values listed in Problem 4. -/
theorem g0_published :
    (List.range 12).map (fun i => g0 (i+1)) = [1,1,2,4,6,8,11,14,17,20,24,28] := by decide

theorem two_slots (q : Nat) : 2 * slots q + q = q * q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [slots]; grind

theorem three_weight (m : Nat) :
    3 * weight (m+2) = 3 * slots (m+2) + (m+2)*(m+1)*m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have := two_slots (m+2)
    simp only [weight, slots] at ih ⊢; grind

/-- The paper's closed form: for `C(k-1,2) < b ≤ C(k,2)` and `b ≥ 2`,
`g₀(b) = 2 C(k-1,3) + (k-2)(b - C(k-1,2))`. -/
theorem g0_closed (b k : Nat) (hb : 2 ≤ b)
    (lo : (k-1)*(k-2)/2 < b) (hi : b ≤ k*(k-1)/2) :
    g0 b = (k-1)*(k-2)*(k-3)/3 + (k-2)*(b - (k-1)*(k-2)/2) := by
  rcases k with _ | _ | _ | m
  · simp at hi; omega
  · simp at hi; omega
  · simp at hi; omega
  simp only [show m+1+1+1-1 = m+2 by omega, show m+1+1+1-2 = m+1 by omega,
    show m+1+1+1-3 = m by omega, show m+1+1+1 = m+3 by omega] at lo hi ⊢
  obtain ⟨eq, le, one, pos⟩ := level_inv b
  have tpos := pos (by omega)
  generalize hq : (level b).1 = q at *
  generalize ht : (level b).2 = t at *
  have s2 := two_slots (m+2)
  have s3 := two_slots (m+3)
  have e2 : (m+2)*(m+2) = (m+2)*(m+1) + (m+2) := by rw [Nat.mul_succ]
  have e3 : (m+3)*(m+3) = (m+3)*(m+2) + (m+3) := by rw [Nat.mul_succ]
  have hk : q = m + 2 := by
    rcases Nat.lt_trichotomy q (m+2) with h | h | h
    · have := slots_mono (show q+1 ≤ m+2 by omega)
      have h' : slots (q+1) = slots q + q := rfl
      omega
    · exact h
    · have := slots_mono (show m+3 ≤ q by omega)
      omega
  subst hk
  have w3 := three_weight m
  have tb : b - (m+2)*(m+1)/2 = t := by omega
  rw [tb]
  have e4 : (m+2)*t = (m+1)*t + t := Nat.succ_mul _ _
  have e5 : 1 ≤ (m+1)*t := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  unfold g0
  rw [hq, ht]
  omega

/-- **Unconditional**: both parts of Problem 4 for every `1 ≤ b ≤ 496`. -/
theorem problem4_upTo496 (b : Nat) (lo : 1 ≤ b) (hi : b ≤ 496) : Answer b := by
  by_cases b1 : b = 1
  · subst b1
    exact ⟨threshold_iff (by decide) (by rw [show g0 1 = 1 by decide]; exact thresholdOne),
      fun h => absurd h (by decide)⟩
  by_cases b2 : b = 2
  · subst b2
    exact ⟨threshold_iff (by decide) (by rw [show g0 2 = 1 by decide]; exact thresholdTwo),
      fun h => absurd h (by decide)⟩
  by_cases b3 : b = 3
  · subst b3
    apply answer_of_optima (by decide) (by decide)
    rw [show g0 3 = 2 by decide]; exact bothThree
  exact answer_of_optima (by omega) (g0_ge_two b (by omega)) (finiteBase b (by omega) hi)

/-- Both parts of Problem 4 for every `b ≥ 1`, from the middle-distance
inequality `MidBound` on the literal construction. -/
theorem problem4_of (Mid : MidBound) (b : Nat) (hb : 1 ≤ b) : Answer b := by
  by_cases small : b ≤ 496
  · exact problem4_upTo496 b hb small
  · exact answer_of_optima (by omega) (g0_ge_two b (by omega))
      (uniformOptima shortBound (middleBound_of Mid) b (by omega))

/-- Both parts in the paper's own terms: rulers are finite sets of integers,
multiplicities count ordered pairs `(a,b)` with `b - a = d`, and the diameter
is `max - min` (`Sets.GEq g n D` means `G(g,n) = D`). -/
def AnswerSets (b : Nat) : Prop :=
  (0 < g0 b ∧ Sets.GEq (g0 b) (g0 b + b) (g0 b + 2*b - 2) ∧
    ∀ g, 0 < g → Sets.GEq g (g+b) (g+2*b-2) → g0 b ≤ g) ∧
  (3 ≤ b → 0 < g0 b - 1 ∧
    Sets.GEq (g0 b - 1) (g0 b - 1 + b) (g0 b + 2*b - 2))

theorem answerSets_of {b : Nat} (h : Answer b) : AnswerSets b := by
  simp only [AnswerSets, Answer, Sets.GEq_iff] at h ⊢
  exact h

/-- **Unconditional**, set formulation: both parts for every `1 ≤ b ≤ 496`. -/
theorem problem4_sets_upTo496 (b : Nat) (lo : 1 ≤ b) (hi : b ≤ 496) : AnswerSets b :=
  answerSets_of (problem4_upTo496 b lo hi)

/-- Set formulation of `problem4_of`. -/
theorem problem4_sets_of (Mid : MidBound) (b : Nat) (hb : 1 ≤ b) : AnswerSets b :=
  answerSets_of (problem4_of Mid b hb)

/-- **Main theorem**: both parts of Problem 4 for every `b ≥ 1`. -/
theorem problem4 (b : Nat) (hb : 1 ≤ b) : Answer b := problem4_of AW.midBound b hb

/-- **Main theorem**, set formulation: both parts for every `b ≥ 1`, with
rulers as finite sets of integers. -/
theorem problem4_sets (b : Nat) (hb : 1 ≤ b) : AnswerSets b :=
  problem4_sets_of AW.midBound b hb

/-- Part 2 is asked at `g₀(b) - 1`, which is `0` for `b ≤ 2`: outside the
paper's definition, where `g` is a positive integer. Even admitting `g = 0`,
`G(0,1) = 0 ≠ g₀(1) + 2·1 - 2`, and no `0`-ruler has two marks. -/
theorem part2_small :
    g0 1 - 1 = 0 ∧ g0 2 - 1 = 0 ∧ Sets.GEq 0 1 0 ∧
      ¬ Sets.GEq 0 (g0 1 - 1 + 1) (g0 1 + 2*1 - 2) ∧ ∀ D, ¬ Sets.GEq 0 (g0 2 - 1 + 2) D := by
  have one : Sets.GEq 0 1 0 := by
    refine ⟨⟨[0], ⟨by simp, fun d hd => ?_⟩, rfl, ⟨0, by simp [Sets.Spans]⟩⟩,
      fun _ _ _ _ _ => Nat.zero_le _⟩
    simp [Sets.rep]; omega
  refine ⟨by decide, by decide, one, ?_, ?_⟩
  · rw [show g0 1 - 1 + 1 = 1 by decide, show g0 1 + 2*1 - 2 = 1 by decide]
    rintro ⟨_, mn⟩
    obtain ⟨A, r, l, hd⟩ := one.1
    exact absurd (mn A 0 r l hd) (by decide)
  · rw [show g0 2 - 1 + 2 = 2 by decide]
    rintro D ⟨⟨A, ⟨nd, cap⟩, l, _⟩, _⟩
    match A, l with
    | [x, y], _ =>
      have ne : x ≠ y := by simpa using nd
      rcases Int.lt_or_gt_of_ne ne with h | h
      · have := cap (y - x) (by omega)
        simp [Sets.rep] at this; omega
      · have := cap (x - y) (by omega)
        simp [Sets.rep] at this; omega

/-- **Main theorem** with the threshold written in the paper's closed form:
for `C(k-1,2) < b ≤ C(k,2)` and `b ≥ 2`, the least `g ≥ 1` with
`G(g,g+b) = g+2b-2` is `2 C(k-1,3) + (k-2)(b - C(k-1,2))`, and for `b ≥ 3`
the optimum one step below it is the same. -/
theorem problem4_sets_closed (b k : Nat) (hb : 2 ≤ b)
    (lo : (k-1)*(k-2)/2 < b) (hi : b ≤ k*(k-1)/2) :
    let g := (k-1)*(k-2)*(k-3)/3 + (k-2)*(b - (k-1)*(k-2)/2)
    (0 < g ∧ Sets.GEq g (g + b) (g + 2*b - 2) ∧
      ∀ c, 0 < c → Sets.GEq c (c+b) (c+2*b-2) → g ≤ c) ∧
    (3 ≤ b → 0 < g - 1 ∧ Sets.GEq (g - 1) (g - 1 + b) (g + 2*b - 2)) := by
  have h := problem4_sets b (by omega)
  unfold AnswerSets at h
  rw [g0_closed b k hb lo hi] at h
  exact h

#print axioms problem4_upTo496
#print axioms problem4
#print axioms problem4_sets_upTo496
#print axioms problem4_sets
#print axioms problem4_of
#print axioms problem4_sets_of
#print axioms problem4_sets_closed
#print axioms g0_closed
#print axioms part2_small

end Golomb
