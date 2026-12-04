import BadScience.RealBound
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
namespace BadScience
open Finset
abbrev Cube (d : ℕ) := Fin d → Bool
def sgn (b : Bool) : ℤ := if b then 1 else -1
noncomputable def dot {d : ℕ} (w : Fin d → ℝ) (x : Cube d) := ∑ i, w i * (sgn (x i) : ℝ)
def bits (p : Vertex) : Cube 8 := fun i => decide (coords p.v i = 1)

private lemma real_coords (p : Vertex) (hp : p ∈ board) (i : Fin 8) :
    sgn (bits p i) = coords p.v i := by
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hp
  fin_cases i <;> simp [sgn,bits,coords,vertex,mkVertex,signAt]

theorem score_bits (w : Fin 8 → ℝ) (p : Vertex) (hp : p ∈ board) :
    score w p.v = dot w (bits p) := by
  unfold score dot
  exact Finset.sum_congr rfl (fun i _ => by rw [real_coords p hp])

private lemma board_unique : (board.map bits).Nodup := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

private lemma board_full : (board.map bits).toFinset = univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup board_unique]
  simp [board, Fintype.card_pi]

theorem sum_board {R : Type*} [AddCommMonoid R] (f : Cube 8 → R) :
    (board.map (fun p => f (bits p))).sum = ∑ x, f x := by
  have aux (l : List (Cube 8)) (h : l.Nodup) :
      (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rcases List.nodup_cons.mp h with ⟨han,hn⟩
      simp [List.toFinset_cons, han, ih hn]
  simpa [List.map_map,Function.comp_def,board_full] using aux _ board_unique

def flip (d : ℕ) : Cube d ≃ Cube d where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

lemma dot_flip {d : ℕ} (w : Fin d → ℝ) (x : Cube d) :
    dot w (flip d x) = -dot w x := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> simp [flip,sgn,h]

private lemma orthogonal (i j : Fin 8) :
    (∑ x : Cube 8, (sgn (x i) : ℝ) * sgn (x j)) = if i=j then 256 else 0 := by
  have all : ∀ i j : Fin 8, (board.map (fun p => sgn (bits p i) * sgn (bits p j))).sum =
      if i=j then (256:ℤ) else 0 := by
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in
    decide +kernel
  have h := all i j
  rw [sum_board (fun x => sgn (x i) * sgn (x j))] at h
  by_cases he : i = j <;> simp only [he,↓reduceIte] at h ⊢ <;> exact_mod_cast h

lemma second_moment (w : Fin 8 → ℝ) (unit : ∑ i, w i ^ 2 = 1) :
    ∑ x : Cube 8, dot w x ^ 2 = 256 := by
  calc
    _ = ∑ x : Cube 8, ∑ i, ∑ j, (w i*w j) * ((sgn (x i):ℝ)*sgn (x j)) := by
      apply Finset.sum_congr rfl; intro x _
      simp only [dot,pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    _ = ∑ i, ∑ j, w i*w j * ∑ x : Cube 8, ((sgn (x i):ℝ)*sgn (x j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = 256 := by
      simp only [orthogonal, mul_ite, mul_zero]
      simp [← pow_two, ← Finset.sum_mul, unit]

theorem half_moment (w : Fin 8 → ℝ) (unit : ∑ i, w i ^ 2 = 1) :
    ∑ x : Cube 8, (max 0 (dot w x))^2 = 128 := by
  let g := fun x : Cube 8 => (max 0 (dot w x))^2
  have sym := (flip 8).sum_comp g
  have h : (∑ x, g x) + (∑ x, g (flip 8 x)) = 256 := by
    rw [← Finset.sum_add_distrib, ← second_moment w unit]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [g]; rw [dot_flip]
    rcases le_total 0 (dot w x) with hp|hn
    · simp [max_eq_right hp, max_eq_left (neg_nonpos.mpr hp)]
    · simp [max_eq_left hn, max_eq_right (neg_nonneg.mpr hn)]
  change ∑ x, g x = 128
  linarith
end BadScience
