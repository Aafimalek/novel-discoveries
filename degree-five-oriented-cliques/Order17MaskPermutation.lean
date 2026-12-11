import Order17RowCoordinates
import Order17CensusAddress

namespace DegreeFiveOClique.Census

private def maskFacts (p : Relabel) : Prop :=
  (∀ m : Fin 16, relabelMask p m.val < 16 ∧
    ∀ i : Fin 4, (relabelMask p m.val).testBit (p i).val = m.val.testBit i.val) ∧
  (∀ i : Fin 4, relabelMask p (2^i.val) = 2^(p i).val) ∧
  (∀ m n : Fin 16, relabelMask p m.val = relabelMask p n.val → m = n)

private instance (p : Relabel) : Decidable (maskFacts p) := by unfold maskFacts; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem maskFacts_of_checked {s p} (hs : s = 1 ∨ s = 2)
    (hp : permittedRelabel s p = true) : maskFacts p := by
  have finiteCheck : ∀ a b c d : Fin 4, ∀ side : Fin 2,
      let f : Relabel := ![a,b,c,d]
      permittedRelabel (side.val+1) f = true → maskFacts f := by decide +kernel
  have he : ![p 0,p 1,p 2,p 3] = p := by funext i; fin_cases i <;> rfl
  have h := finiteCheck (p 0) (p 1) (p 2) (p 3)
  simp only [he] at h
  rcases hs with rfl | rfl
  · exact h 0 hp
  · exact h 1 hp

/-- A checked permutation of the anchor bits permutes the sixteen mask values. -/
noncomputable def maskPerm {s p} (hs : s = 1 ∨ s = 2) (hp : permittedRelabel s p = true) :
    Equiv.Perm (Fin 16) :=
  let h := maskFacts_of_checked hs hp
  let f (m : Fin 16) : Fin 16 := ⟨relabelMask p m.val, (h.1 m).1⟩
  let hi : Function.Injective f := fun _ _ e => h.2.2 _ _ (congrArg Fin.val e)
  Equiv.ofBijective f ⟨hi, Finite.injective_iff_surjective.mp hi⟩

theorem maskPerm_bit {s p} (hs : s = 1 ∨ s = 2) (hp : permittedRelabel s p = true)
    (m : Fin 16) (i : Fin 4) :
    ((maskPerm hs hp m).val).testBit (p i).val = m.val.testBit i.val :=
  ((maskFacts_of_checked hs hp).1 m).2 i

theorem maskPerm_val {s p} (hs : s = 1 ∨ s = 2) (hp : permittedRelabel s p = true)
    (m : Fin 16) : (maskPerm hs hp m).val = relabelMask p m.val := rfl

theorem row_mask_count {s E M D idx p row} (hs : s = 1 ∨ s = 2)
    (h : RealizesTable s E M D idx p row) (hz : M 0 = 0) (m : Fin 16) :
    row.masks.count (maskPerm hs h.relabel m).val = (M m).toNat := by
  obtain ⟨_,multi,single⟩ := decode_rowCode hs h.coordinates
  have hsingle (i : Fin 4) := (maskFacts_of_checked hs h.relabel).2.1 i
  have pat : m = 0 ∨ (∃ i : Fin 4, m.val = 2^i.val) ∨
      m.val ∈ [3,5,6,7,9,10,11,12,13,14,15] := by revert m; decide
  rcases pat with rfl | ⟨i,hi⟩ | hm
  · have hvalid := table_rows_valid hs h.address
    simp only [validRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hvalid
    have hn : 0 ∉ row.masks := fun h0 => by have := hvalid.1.2 0 h0; omega
    have h0 : relabelMask p 0 = 0 := by rfl
    simpa [maskPerm_val,h0,hz] using List.count_eq_zero.mpr hn
  · have eqm : m = (2^i.val : Nat) := by
      fin_cases i <;> exact Fin.ext hi
    rw [maskPerm_val,hi,hsingle]
    exact (single i).symm.trans (by simp [singles,eqm])
  · exact (multi m hm).symm

end DegreeFiveOClique.Census
