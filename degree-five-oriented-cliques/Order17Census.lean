import Order17CaseConditions

open Finset
open scoped BigOperators

namespace DegreeFiveOClique

/-- Split the anchor, its four neighbors and the twelve exterior vertices. -/
theorem sum_anchor_blocks (f : Fin 17 → ℤ) :
    ∑ x, f x = f 0 + (∑ i, f (anchorNeighbor i)) + ∑ j, f (outsideLabel j) := by
  rw [Fin.sum_univ_add (a := 5) (b := 12), Fin.sum_univ_succ]
  rfl

/-- Count columns by their actual four-bit mask, independently of exterior labels. -/
def maskMultiplicity (B : Fin 17 → Fin 17 → Bool) (s : Nat) (m : Fin 16) : ℤ :=
  ∑ j : Fin 12, if maskCode B s (outsideLabel j) = m.val then 1 else 0

def internalArc (B : Fin 17 → Fin 17 → Bool) (i j : Fin 4) : ℤ :=
  a B (anchorNeighbor i) (anchorNeighbor j)

def fixedDegree (E : Fin 4 → Fin 4 → ℤ) (s : Nat) (i : Fin 4) : ℤ :=
  ∑ j, if i.val < s then E i j else E j i

def oppositeDegree (E : Fin 4 → Fin 4 → ℤ) (s : Nat) (i : Fin 4) : ℤ :=
  ∑ j, if i.val < s then E j i else E i j

def columnDegree (M : Fin 16 → ℤ) (i : Fin 4) : ℤ :=
  ∑ m, if m.val.testBit i.val then M m else 0

/-- Integer constraints on the census coordinates before quotienting by block permutations. -/
structure FeasibleCensus (s : Nat) (E : Fin 4 → Fin 4 → ℤ)
    (M : Fin 16 → ℤ) (D : Fin 4 → ℤ) : Prop where
  loopless : ∀ i, E i i = 0
  nonnegArc : ∀ i j, 0 ≤ E i j
  oriented : ∀ i j, E i j + E j i ≤ 1
  nonnegMask : ∀ m, 0 ≤ M m
  nonempty : M 0 = 0
  columns : ∑ m, M m = 12
  degrees : ∀ i, D i = fixedDegree E s i + columnDegree M i
  bounds : ∀ i, 1 ≤ D i ∧ D i ≤ 4 - oppositeDegree E s i
  lower : 12 ≤ ∑ i, D i
  budget : (∑ i, D i) ≤ 18 - ((s : ℤ) - 2)^2 -
    2 * ((univ.filter (fun i => D i = 1 ∨ D i = 4)).card : ℤ)

private theorem mask_histogram (B : Fin 17 → Fin 17 → Bool) (s : Nat)
    (hr : ∀ j, maskCode B s (outsideLabel j) < 16) (f : Fin 16 → ℤ) :
    (∑ m, f m * maskMultiplicity B s m) =
      ∑ j, f ⟨maskCode B s (outsideLabel j), hr j⟩ := by
  simp only [maskMultiplicity, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  let m : Fin 16 := ⟨maskCode B s (outsideLabel j), hr j⟩
  have he (n : Fin 16) : maskCode B s (outsideLabel j) = n.val ↔ m = n :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp only [he, sum_ite_eq, mem_univ, if_true]
  rfl

private theorem columnDegree_eq (B : Fin 17 → Fin 17 → Bool) (s : Nat)
    (hr : ∀ j, maskCode B s (outsideLabel j) < 16) (i : Fin 4) :
    columnDegree (maskMultiplicity B s) i =
      ∑ j : Fin 12, if continuationBit B s (outsideLabel j) i then 1 else 0 := by
  simpa [columnDegree, ite_mul, maskCode_testBit] using
    mask_histogram B s hr (fun m => if m.val.testBit i.val then 1 else 0)

private theorem census_budget (B : Fin 17 → Fin 17 → Bool) (s : Nat)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    (univ.filter (fun i => continuationDegree B s i = 1 ∨ continuationDegree B s i = 4)).card ≤
      ((univ.erase 0).filter (fun v => outD B v = 1 ∨ outD B v = 4)).card := by
  apply card_le_card_of_injOn anchorNeighbor
  · intro i hi
    have hn : anchorNeighbor i ≠ 0 := by
      intro eq
      have hv := congrArg Fin.val eq
      change i.val + 1 = 0 at hv
      omega
    have hg := hd _ hn
    rcases (mem_filter.mp hi).2 with h | h <;>
      simp only [continuationDegree] at h <;> split at h <;>
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hn,mem_univ _⟩, by omega⟩
  · intro i _ j _ h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change i.val + 1 = j.val + 1 at hv
    omega

/-- Every pinned graph realizes all linear constraints used by the anchor census. -/
theorem pinned_feasibleCensus (B : Fin 17 → Fin 17 → Bool) (h : Oclique B) {s : Nat}
    (hs : s = 1 ∨ s = 2)
    (hp : ∀ x, B 0 x = decide (0 < x.val ∧ x.val ≤ s))
    (hq : ∀ x, B x 0 = decide (s < x.val ∧ x.val ≤ 4))
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    FeasibleCensus s (internalArc B) (maskMultiplicity B s) (continuationDegree B s) := by
  have h4 : s ≤ 4 := by omega
  have hr (j : Fin 12) := maskCode_range B h h4 hp hq
    (v := outsideLabel j) (by change 5 ≤ j.val + 5; omega)
  have hlt (j : Fin 12) : maskCode B s (outsideLabel j) < 16 := by have := hr j; omega
  have hzero : outD B 0 = (s : ℤ) ∧ inD B 0 = 4 - (s : ℤ) := by
    simp only [outD, inD, a, hp, hq]
    rcases hs with rfl | rfl <;> decide
  have hdeg (v : Fin 17) : outD B v + inD B v ≤ 5 := by
    by_cases hv : v = 0
    · subst v; omega
    · rw [hd v hv]
  refine ⟨fun i => by simp [internalArc, a, h.1], fun i j => a_nonneg B _ _, ?_,
    fun m => sum_nonneg fun j _ => by split <;> decide, ?_, ?_, ?_, ?_,
    (continuationDegree_budget B h h4 hp hq (by omega) hd).1, ?_⟩
  · intro i j
    cases he : B (anchorNeighbor i) (anchorNeighbor j)
    · cases hf : B (anchorNeighbor j) (anchorNeighbor i) <;> simp [internalArc, a, he, hf]
    · simp [internalArc, a, he, h.2.1 _ _ he]
  · apply sum_eq_zero
    intro j _
    have := hr j
    change (if maskCode B s (outsideLabel j) = 0 then (1 : ℤ) else 0) = 0
    rw [if_neg (by omega)]
  · simpa using mask_histogram B s hlt (fun _ => 1)
  · intro i
    rw [columnDegree_eq B s hlt]
    have hpos : 0 < (anchorNeighbor i).val := by change 0 < i.val + 1; omega
    have hnear : (anchorNeighbor i).val ≤ 4 := by change i.val + 1 ≤ 4; omega
    by_cases hi : i.val < s
    · have hx : (anchorNeighbor i).val ≤ s := by change i.val + 1 ≤ s; omega
      simp only [continuationDegree, hx, if_true, outD, fixedDegree, hi, continuationBit]
      rw [sum_anchor_blocks]
      simp [internalArc, a, hq, Nat.not_lt.mpr hx]
    · have hx : ¬ (anchorNeighbor i).val ≤ s := by change ¬ i.val + 1 ≤ s; omega
      simp only [continuationDegree, hx, if_false, inD, fixedDegree, hi, continuationBit]
      rw [sum_anchor_blocks]
      simp [internalArc, a, hp, hx]
  · intro i
    refine ⟨(continuationDegree_bounds B h hdeg s i).1, ?_⟩
    have hpos : 0 < (anchorNeighbor i).val := by change 0 < i.val + 1; omega
    have hnear : (anchorNeighbor i).val ≤ 4 := by change i.val + 1 ≤ 4; omega
    have hn : anchorNeighbor i ≠ 0 := by intro e; simp [e] at hpos
    have H := hd _ hn
    by_cases hi : i.val < s
    · have hx : (anchorNeighbor i).val ≤ s := by change i.val + 1 ≤ s; omega
      have hsum := sum_anchor_blocks (fun v => a B v (anchorNeighbor i))
      change inD B _ = _ at hsum
      have hp1 : a B 0 (anchorNeighbor i) = 1 := by simp [a, hp, hpos, hx]
      rw [hp1] at hsum
      have nn := sum_nonneg (s := (univ : Finset (Fin 12))) (fun j _ => a_nonneg B (outsideLabel j) (anchorNeighbor i))
      simp [continuationDegree, hx, oppositeDegree, hi, internalArc]
      omega
    · have hx : ¬ (anchorNeighbor i).val ≤ s := by change ¬ i.val + 1 ≤ s; omega
      have hsum := sum_anchor_blocks (fun v => a B (anchorNeighbor i) v)
      change outD B _ = _ at hsum
      have hq1 : a B (anchorNeighbor i) 0 = 1 := by simp [a, hq, Nat.lt_of_not_ge hx, hnear]
      rw [hq1] at hsum
      have nn := sum_nonneg (s := (univ : Finset (Fin 12))) (fun j _ => a_nonneg B (anchorNeighbor i) (outsideLabel j))
      simp [continuationDegree, hx, oppositeDegree, hi, internalArc]
      omega
  · have H := continuationDegree_budget B h h4 hp hq (by omega) hd
    have hc := census_budget B s hd
    dsimp only at H
    rw [hzero.1] at H
    omega

#print axioms pinned_feasibleCensus

end DegreeFiveOClique
