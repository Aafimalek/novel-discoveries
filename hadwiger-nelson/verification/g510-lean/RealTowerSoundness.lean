import TowerArithmetic
import G510RealRoots
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.LinearCombination

namespace PlaneColouring

namespace Tower

noncomputable def eval : (ts : List ℚ) → Tower ts → ℝ
  | [], a => Rat.cast (K := ℝ) a
  | r :: ts, (a,b) => eval ts a + eval ts b * lightweightSqrt (r : ℝ)

@[simp] theorem eval_zero (ts : List ℚ) : eval ts (zero ts) = 0 := by
  induction ts with
  | nil => simp [eval,zero]
  | cons r ts ih => simp [eval,zero,ih]

@[simp] theorem eval_one (ts : List ℚ) : eval ts (one ts) = 1 := by
  induction ts with
  | nil => simp [eval,one]
  | cons r ts ih => simp [eval,one,ih]

@[simp] theorem eval_add (ts : List ℚ) (x y : Tower ts) :
    eval ts (add ts x y) = eval ts x + eval ts y := by
  induction ts with
  | nil => exact Rat.cast_add (α := ℝ) x y
  | cons r ts ih =>
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    simp [eval,add,ih]
    ring

@[simp] theorem eval_sub (ts : List ℚ) (x y : Tower ts) :
    eval ts (sub ts x y) = eval ts x - eval ts y := by
  induction ts with
  | nil => exact Rat.cast_sub (α := ℝ) x y
  | cons r ts ih =>
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    simp [eval,sub,ih]
    ring

@[simp] theorem eval_scale (k : ℚ) (ts : List ℚ) (x : Tower ts) :
    eval ts (scale k ts x) = (k : ℝ)*eval ts x := by
  induction ts with
  | nil => exact Rat.cast_mul (α := ℝ) k x
  | cons r ts ih =>
    rcases x with ⟨a,b⟩
    simp [eval,scale,ih]
    ring

@[simp] theorem eval_mul (ts : List ℚ) (nn : ∀ r ∈ ts, 0 ≤ r) (x y : Tower ts) :
    eval ts (mul ts x y) = eval ts x * eval ts y := by
  induction ts with
  | nil => exact Rat.cast_mul (α := ℝ) x y
  | cons r ts ih =>
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    have n₁ : 0 ≤ (r : ℝ) := Rat.cast_nonneg.mpr (nn r (by simp))
    have n₂ : ∀ r ∈ ts, 0 ≤ r := fun r h => nn r (List.mem_cons_of_mem _ h)
    simp only [eval,mul,eval_add,eval_scale,ih n₂]
    linear_combination -(eval ts b * eval ts d)*sq_lightweightSqrt n₁

end Tower

/-- A rational unit-test equality gives the corresponding real squared-distance identity. -/
theorem real_sq_dist_of_towerUnitTest (ts : List ℚ) (nn : ∀ r ∈ ts, 0 ≤ r)
    (p q : TowerPoint ts) (h : towerUnitTest ts p q = true) :
    (Tower.eval ts p.1 - Tower.eval ts q.1)^2 +
      (Tower.eval ts p.2 - Tower.eval ts q.2)^2 = 1 := by
  have checked := congrArg (Tower.eval ts) (of_decide_eq_true h)
  simp only [Tower.eval_add, Tower.eval_mul ts nn, Tower.eval_sub, Tower.eval_one,
    ← pow_two] at checked
  exact checked

#print axioms Tower.eval_mul
#print axioms real_sq_dist_of_towerUnitTest

end PlaneColouring
