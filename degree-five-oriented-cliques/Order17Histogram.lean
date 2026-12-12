import Order17RowBudget

open Finset

namespace DegreeFiveOClique.Census

def hist (B : Fin 17 → Fin 17 → Bool) (k : ℤ) : ℤ :=
  ∑ j, if outD B (outsideLabel j) = k then 1 else 0

def nearDelta (s : Nat) (row : CaseRow) (i : Fin 4) : ℤ :=
  if (anchorNeighbor i).val ≤ s then 2 * row.degrees i - 5 else 5 - 2 * row.degrees i

def anchorDelta (s : Nat) : ℤ := 2 * (s : ℤ) - 4

theorem hist_nonneg (B k) : 0 ≤ hist B k := by
  apply sum_nonneg
  intro j _
  split <;> decide

theorem PinnedRow.delta {B s row sorted} (p : PinnedRow B s row sorted)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) (i : Fin 4) :
    discrepancy B (anchorNeighbor i) = nearDelta s row i := by
  have hn : anchorNeighbor i ≠ 0 := by
    intro he; have := congrArg Fin.val he; change i.val+1=0 at this; omega
  have := hd _ hn
  unfold discrepancy nearDelta
  rw [←p.directions]
  simp only [continuationDegree]
  split <;> omega

theorem PinnedRow.maxDegree {B s row sorted} (p : PinnedRow B s row sorted) (hs : s = 1 ∨ s = 2)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) (x) : outD B x + inD B x ≤ 5 := by
  obtain ⟨ho,hi⟩ := p.anchor_degrees hs
  by_cases hx : x = 0
  · subst x; omega
  · rw [hd _ hx]

theorem PinnedRow.anchor_delta {B s row sorted} (p : PinnedRow B s row sorted) (hs : s = 1 ∨ s = 2) :
    discrepancy B 0 = anchorDelta s := by
  obtain ⟨ho,hi⟩ := p.anchor_degrees hs
  unfold discrepancy anchorDelta
  omega

theorem histogram_exact {B s row sorted} (h : Oclique B) (hs : s = 1 ∨ s = 2) (p : PinnedRow B s row sorted)
    (hd : ∀ v, v ≠ 0 → outD B v + inD B v = 5) :
    hist B 1 + hist B 2 + hist B 3 + hist B 4 = 12 ∧
    exteriorFlags B = hist B 1 + hist B 4 ∧
    anchorDelta s + (∑ i, nearDelta s row i) +
      (-3 * hist B 1 - hist B 2 + hist B 3 + 3 * hist B 4) = 0 := by
  let d (j) := outD B (outsideLabel j)
  let c (k : ℤ) (j) : ℤ := if d j = k then 1 else 0
  have facts (j) :
      c 1 j + c 2 j + c 3 j + c 4 j = 1 ∧ extreme (d j) = c 1 j + c 4 j ∧
      discrepancy B (outsideLabel j) = -3 * c 1 j - c 2 j + c 3 j + 3 * c 4 j := by
    have hn : outsideLabel j ≠ 0 := by
      intro he; have := congrArg Fin.val he; change j.val+5=0 at this; omega
    have ht := hd _ hn
    have ho := order17_positive_out B h (by simp) (p.maxDegree hs hd) (outsideLabel j)
    have hi := order17_positive_in B h (by simp) (p.maxDegree hs hd) (outsideLabel j)
    have hc : d j = 1 ∨ d j = 2 ∨ d j = 3 ∨ d j = 4 := by unfold d; omega
    unfold discrepancy
    change d j + _ = 5 at ht
    change _ ∧ _ ∧ d j - _ = _
    rcases hc with he | he | he | he <;> norm_num [c,extreme,he] <;> omega
  have hn := sum_congr (s₁ := univ) rfl fun j _ => (facts j).1
  have hf := sum_congr (s₁ := univ) rfl fun j _ => (facts j).2.1
  have hw := sum_congr (s₁ := univ) rfl fun j _ => (facts j).2.2
  have ht : (∑ x, discrepancy B x) = 0 := by
    unfold discrepancy outD inD
    rw [sum_sub_distrib,sub_eq_zero]
    exact sum_comm
  rw [sum_anchor_blocks,p.anchor_delta hs,hw] at ht
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,p.delta hd] at hn hf ht
  exact ⟨by simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one] using hn,hf,ht⟩

#print axioms histogram_exact

end DegreeFiveOClique.Census
