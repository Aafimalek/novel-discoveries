import BadScience.MatrixDefs
import Mathlib.Algebra.BigOperators.Field
namespace BadScience
open Finset
private def splitRow (r : Fin 5) (i : Fin (4+r.val)) : Bool :=
  decide (i.val % 4 < r.val)
private def raw (r : Fin 5) (i : Fin (4+r.val)) : Fin 4 → ℤ :=
  ![1,signAt (i.val%4) 0,signAt (i.val%4) 1,
    if splitRow r i then (if i.val < 4 then 1 else -1) else 0]
private def rawDot (r : Fin 5) (i : Fin (4+r.val)) (x : Cube 4) :=
  ∑ j, raw r i j * sgn (x j)
private def special (r : Fin 5) (x : Cube 4) : Bool :=
  decide ((if x 1 == x 0 then 1 else 0) + (if x 2 == x 0 then 2 else 0) < r.val)

private theorem norm_data : ∀ (r : Fin 5) (i : Fin (4+r.val)),
    ∑ j, raw r i j ^ 2 = if splitRow r i then 4 else 3 := by decide +kernel

private theorem witness_data : ∀ (r : Fin 5) (x : Cube 4), ∃ i : Fin (4+r.val),
    splitRow r i = special r x ∧ |rawDot r i x| = if special r x then 4 else 3 := by
  decide +kernel

private theorem count_data : ∀ r : Fin 5,
    (univ.filter (fun x : Cube 4 => special r x = true)).card = 4*r.val := by decide +kernel

private noncomputable def scale (r : Fin 5) (i : Fin (4+r.val)) : ℝ :=
  if splitRow r i then 2 else Real.sqrt 3
private noncomputable def exampleRows (r : Fin 5) (i : Fin (4+r.val)) (j : Fin 4) : ℝ :=
  raw r i j / scale r i

private theorem example_unit (r : Fin 5) : UnitRows (exampleRows r) := by
  intro i
  simp only [exampleRows,div_pow,← Finset.sum_div]
  have norm := norm_data r i
  have hr : (∑ j, (raw r i j : ℝ)^2) = (if splitRow r i then 4 else 3) := by
    cases he : splitRow r i <;> simp [he] at norm ⊢ <;> exact_mod_cast norm
  rw [hr]; unfold scale
  cases splitRow r i <;> norm_num [sqrt3_sq]

private instance (r : Fin 5) : NeZero (4+r.val) := ⟨by omega⟩

private theorem example_lower (r : Fin 5) : opt (4+r.val) ≤ beta (exampleRows r) := by
  let good := fun x : Cube 4 => if special r x then (2:ℝ) else Real.sqrt 3
  have pt (x : Cube 4) : good x ≤ peak (exampleRows r) x := by
    obtain ⟨i,hi,hv⟩ := witness_data r x
    apply (Finset.le_sup' (fun i => |dot (exampleRows r i) x|) (Finset.mem_univ i)).trans'
    have eqn : dot (exampleRows r i) x = (rawDot r i x:ℝ) / scale r i := by
      simp only [dot,exampleRows,rawDot,Int.cast_sum,Int.cast_mul,← Finset.sum_div,
        div_mul_eq_mul_div]
    rw [eqn,abs_div,← Int.cast_abs,hv]
    dsimp [good,scale]; rw [hi]
    cases special r x <;> norm_num [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := Finset.sum_le_sum (s := univ) (fun x _ => pt x)
  have eqn (x : Cube 4) : good x =
      Real.sqrt 3 + (if special r x then (1:ℝ) else 0)*(2-Real.sqrt 3) := by
    cases hx : special r x <;> simp [good,hx]
  simp_rw [eqn] at h
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at h
  have hc : (∑ x : Cube 4, if special r x then (1:ℝ) else 0) = 4*(r.val:ℝ) := by
    simpa only [Finset.sum_boole] using (show ((univ.filter (fun x : Cube 4 => special r x = true)).card:ℝ) =
      4*(r.val:ℝ) by exact_mod_cast count_data r)
  rw [hc] at h; simp [Cube,Fintype.card_pi] at h
  unfold opt beta; push_cast; norm_num
  linarith

theorem attained {k d : ℕ} [NeZero k] (hk₀ : 4 ≤ k) (hk₁ : k ≤ 8) (hd : 4 ≤ d) :
    ∃ A : Fin k → Fin d → ℝ, UnitRows A ∧ opt k ≤ beta A := by
  induction hd with
  | refl =>
    obtain ⟨r, rfl⟩ : ∃ r : Fin 5, k = 4+r.val := ⟨⟨k-4,by omega⟩,by simp; omega⟩
    exact ⟨exampleRows r,example_unit r,example_lower r⟩
  | step _ ih =>
    obtain ⟨A,hu,hb⟩ := ih
    exact ⟨pad A,pad_unit A hu,by simpa [beta_pad] using hb⟩

end BadScience
