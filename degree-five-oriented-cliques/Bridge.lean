import Proof
import Mathlib.GroupTheory.Perm.Cycle.Factors

open scoped BigOperators
open Finset
namespace DegreeFiveOClique
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma one_rel (p : V → Prop) [DecidablePred p]
    (h : (∑ x, if p x then (1 : ℤ) else 0) = 1) : ∃! x, p x := by
  have he : (∑ x, if p x then (1 : ℤ) else 0) = ((univ.filter p).card : ℤ) := by
    rw [← sum_filter]
    simp
  rw [he] at h
  have hc : (univ.filter p).card = 1 := by exact_mod_cast h
  obtain ⟨x, hx⟩ := card_eq_one.mp hc
  refine ⟨x, ?_, fun y hy => ?_⟩
  · exact (mem_filter.mp (by rw [hx]; simp : x ∈ univ.filter p)).2
  · have hy' : y ∈ univ.filter p := mem_filter.mpr ⟨mem_univ _,hy⟩
    simpa [hx] using hy'

noncomputable def bijOfUnique {X Y : Type*} {R : X → Y → Prop}
    (h : ∀ x, ∃! y, R x y) (k : ∀ y, ∃! x, R x y) : X ≃ Y where
  toFun x := Classical.choose (h x)
  invFun y := Classical.choose (k y)
  left_inv x := ((Classical.choose_spec (k (Classical.choose (h x)))).2 x
    (Classical.choose_spec (h x)).1).symm
  right_inv y := ((Classical.choose_spec (h (Classical.choose (k y)))).2 y
    (Classical.choose_spec (k y)).1).symm

lemma bijOfUnique_iff {X Y : Type*} {R : X → Y → Prop}
    (h : ∀ x, ∃! y, R x y) (k : ∀ y, ∃! x, R x y) (x : X) (y : Y) :
    y = bijOfUnique h k x ↔ R x y := by
  change y = Classical.choose (h x) ↔ R x y
  constructor
  · rintro rfl; exact (Classical.choose_spec (h x)).1
  · exact (Classical.choose_spec (h x)).2 y

lemma restrictUnique {p : V → Prop} {q : V → Prop} (h : ∃! v, p v ∧ q v) :
    ∃! v : {v // p v}, q v.val := by
  obtain ⟨x, hx, hu⟩ := h
  exact ⟨⟨x, hx.1⟩, hx.2, fun y hy => Subtype.ext (hu y.val ⟨y.property, hy⟩)⟩

noncomputable section
variable (A : V → V → Bool)
def plus (v : V) : Prop := t A v = 1
abbrev P := {v // plus A v}
abbrev N := {v // ¬plus A v}

lemma sameUnique (hv : ∀ x, sameOut A x = 1 ∧ sameIn A x = 1) (x : V) :
    (∃! y, t A x = t A y ∧ A x y = true) ∧
    (∃! y, t A x = t A y ∧ A y x = true) := by
  classical
  constructor
  · apply one_rel
    have H := (hv x).1
    unfold sameOut a at H
    convert H using 1
    apply sum_congr rfl
    intro y _
    by_cases e : t A x = t A y <;> simp [e]
  · apply one_rel
    have H := (hv x).2
    unfold sameIn a at H
    convert H using 1
    apply sum_congr rfl
    intro y _
    by_cases e : t A x = t A y <;> simp [e]

lemma plusOut (hv : ∀ x, sameOut A x = 1 ∧ sameIn A x = 1) (x : P A) :
    ∃! y : P A, A x.val y.val = true := by
  apply restrictUnique (p := plus A) (q := fun v => A x.val v = true)
  have h := (sameUnique A hv x.val).1
  have hx : t A x.val = 1 := x.property
  simpa only [plus, hx, show ∀ y : V, (1 : ℤ) = t A y ↔ t A y = 1 from fun _ => eq_comm] using h

lemma plusIn (hv : ∀ x, sameOut A x = 1 ∧ sameIn A x = 1) (x : P A) :
    ∃! y : P A, A y.val x.val = true := by
  apply restrictUnique (p := plus A) (q := fun v => A v x.val = true)
  have h := (sameUnique A hv x.val).2
  have hx : t A x.val = 1 := x.property
  simpa only [plus, hx, show ∀ y : V, (1 : ℤ) = t A y ↔ t A y = 1 from fun _ => eq_comm] using h

lemma minusOut (hd : ∀ x, t A x = 1 ∨ t A x = -1)
    (hv : ∀ x, sameOut A x = 1 ∧ sameIn A x = 1) (x : N A) :
    ∃! y : N A, A x.val y.val = true := by
  apply restrictUnique (p := fun v => ¬ plus A v) (q := fun v => A x.val v = true)
  have hx : t A x.val = -1 := (hd x.val).resolve_left x.property
  have he (y : V) : ¬plus A y ↔ t A x.val = t A y := by
    unfold plus; rcases hd y with h | h <;> simp [hx,h]
  simpa only [he] using (sameUnique A hv x.val).1

lemma minusIn (hd : ∀ x, t A x = 1 ∨ t A x = -1)
    (hv : ∀ x, sameOut A x = 1 ∧ sameIn A x = 1) (x : N A) :
    ∃! y : N A, A y.val x.val = true := by
  apply restrictUnique (p := fun v => ¬ plus A v) (q := fun v => A v x.val = true)
  have hx : t A x.val = -1 := (hd x.val).resolve_left x.property
  have he (y : V) : ¬plus A y ↔ t A x.val = t A y := by
    unfold plus; rcases hd y with h | h <;> simp [hx,h]
  simpa only [he] using (sameUnique A hv x.val).2

lemma crossOut (hdo : ∀ x : N A, outD A x.val = 2)
    (hd : ∀ x, t A x = 1 ∨ t A x = -1)
    (hv : ∀ x, sameOut A x = 1 ∧ sameIn A x = 1) (x : N A) :
    ∃! y : P A, A x.val y.val = true := by
  classical
  apply restrictUnique (p := plus A) (q := fun v => A x.val v = true)
  apply one_rel
  have hx : t A x.val = -1 := (hd x.val).resolve_left x.property
  have H : (∑ y, if plus A y ∧ A x.val y = true then (1 : ℤ) else 0) =
      outD A x.val - sameOut A x.val := by
    simp only [outD,sameOut,←sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    rcases hd y with h | h <;> simp [plus,hx,h,a]
  rw [H,hdo,(hv x.val).1]
  rfl

lemma crossIn (hdi : ∀ x : P A, inD A x.val = 2)
    (hd : ∀ x, t A x = 1 ∨ t A x = -1)
    (hv : ∀ x, sameOut A x = 1 ∧ sameIn A x = 1) (x : P A) :
    ∃! y : N A, A y.val x.val = true := by
  classical
  apply restrictUnique (p := fun v => ¬ plus A v) (q := fun v => A v x.val = true)
  apply one_rel
  have hx : t A x.val = 1 := x.property
  have H : (∑ y, if ¬plus A y ∧ A y x.val = true then (1 : ℤ) else 0) =
      inD A x.val - sameIn A x.val := by
    simp only [inD,sameIn,←sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    rcases hd y with h | h <;> simp [plus,hx,h,a]
  rw [H,hdi,(hv x.val).2]
  rfl

end
end DegreeFiveOClique
