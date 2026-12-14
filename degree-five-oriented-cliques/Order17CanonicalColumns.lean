import Order17MaskPermutation
import Order17Exhaustive

open Finset
open scoped BigOperators

namespace DegreeFiveOClique.Census

private theorem count_columns {n : Nat} (f : Fin n → Nat) (k : Nat) :
    ((List.ofFn f).count k : ℤ) = ∑ j, if f j = k then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,Nat.cast_add,ih]
    by_cases he : f 0 = k <;> simp [he,add_comm]

/-- Sort the graph's actual exterior vertices after permuting the four anchor bits.
The resulting list is the archive row, with outdegrees increasing within each tie. -/
theorem canonical_columns (B : Fin 17 → Fin 17 → Bool) {s idx p row}
    (hs : s = 1 ∨ s = 2)
    (h : RealizesTable s (internalArc B) (maskMultiplicity B s) (continuationDegree B s) idx p row)
    (range : ∀ j, 1 ≤ maskCode B s (outsideLabel j) ∧ maskCode B s (outsideLabel j) < 16)
    (hd : ∀ j, outD B (outsideLabel j) ≤ 5) :
    ∃ J : Equiv.Perm (Fin 12),
      List.ofFn (fun j => relabelMask p (maskCode B s (outsideLabel (J j)))) = row.masks ∧
      ∀ i j, i ≤ j →
        maskCode B s (outsideLabel (J i)) = maskCode B s (outsideLabel (J j)) →
        outD B (outsideLabel (J i)) ≤ outD B (outsideLabel (J j)) := by
  let orig (j : Fin 12) : Fin 16 := ⟨maskCode B s (outsideLabel j), (range j).2⟩
  let perm := maskPerm hs h.relabel
  let code (j : Fin 12) := (perm (orig j)).val
  let deg (j : Fin 12) := outD B (outsideLabel j)
  have hz : maskMultiplicity B s 0 = 0 := by
    apply sum_eq_zero
    intro j _
    exact if_neg (by have := (range j).1; change maskCode B s (outsideLabel j) ≠ 0; omega)
  have valid := table_rows_valid hs h.address
  simp only [validRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  have permRows : (List.ofFn code).Perm row.masks := by
    apply List.perm_iff_count.mpr
    intro v
    by_cases hv : v < 16
    · obtain ⟨m,hm⟩ := perm.surjective (⟨v,hv⟩ : Fin 16)
      have he : (perm m).val = v := congrArg Fin.val hm
      have rowCount := row_mask_count hs h hz m
      change row.masks.count (perm m).val = _ at rowCount
      rw [he] at rowCount
      rw [rowCount]
      have hc := count_columns code v
      have eq (j : Fin 12) : code j = v ↔ maskCode B s (outsideLabel j) = m.val := by
        change (perm (orig j)).val = v ↔ (orig j).val = m.val
        rw [← he,Fin.val_inj,Fin.val_inj,perm.injective.eq_iff]
      simp only [eq] at hc
      change ((List.ofFn code).count v : ℤ) = maskMultiplicity B s m at hc
      omega
    · have hn : v ∉ row.masks := fun hv' => by have := (valid.1.2 _ hv').2; omega
      have hn' : v ∉ List.ofFn code := by
        intro hm
        obtain ⟨j,hj⟩ := List.mem_ofFn.mp hm
        have hi := (perm (orig j)).isLt
        change (perm (orig j)).val = v at hj
        omega
      exact (List.count_eq_zero.mpr hn').trans (List.count_eq_zero.mpr hn).symm
  obtain ⟨J,hJ⟩ := sortFin (fun j => 6 * code j + (deg j).toNat)
  have hc : Monotone (code ∘ J) := by
    intro i j hij
    have hkey := hJ hij
    change 6 * code (J i) + (deg (J i)).toNat ≤ 6 * code (J j) + (deg (J j)).toNat at hkey
    have hj : deg (J j) ≤ 5 := hd _
    change code (J i) ≤ code (J j)
    omega
  refine ⟨J, List.eq_of_perm_of_sorted ((J.ofFn_comp_perm code).trans permRows)
    hc.ofFn_sorted valid.2, ?_⟩
  intro i j hij hmask
  have he : orig (J i) = orig (J j) := Fin.ext hmask
  have hc' : code (J i) = code (J j) := congrArg (fun m => (perm m).val) he
  have hkey := hJ hij
  change 6 * code (J i) + (deg (J i)).toNat ≤ 6 * code (J j) + (deg (J j)).toNat at hkey
  have hi : 0 ≤ deg (J i) := out_nonneg _ _
  have hj : 0 ≤ deg (J j) := out_nonneg _ _
  change deg (J i) ≤ deg (J j)
  omega

#print axioms canonical_columns

end DegreeFiveOClique.Census
