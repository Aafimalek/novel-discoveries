import Order17CanonicalColumns

namespace DegreeFiveOClique.Census

private abbrev Blocks := (Fin 1 ⊕ Fin 4) ⊕ Fin 12

private def labels : Blocks ≃ Fin 17 :=
  ((finSumFinEquiv : Fin 1 ⊕ Fin 4 ≃ Fin 5).sumCongr (Equiv.refl (Fin 12))).trans finSumFinEquiv

private theorem label_zero : labels (.inl (.inl 0)) = 0 := rfl

private theorem label_near (i : Fin 4) : labels (.inl (.inr i)) = anchorNeighbor i := by
  fin_cases i <;> rfl

private theorem label_out (j : Fin 12) : labels (.inr j) = outsideLabel j := by
  fin_cases j <;> rfl

theorem extend_blocks (P : Equiv.Perm (Fin 4)) (J : Equiv.Perm (Fin 12)) :
    ∃ F : Equiv.Perm (Fin 17), F 0 = 0 ∧
      (∀ i, F (anchorNeighbor i) = anchorNeighbor (P i)) ∧
      (∀ j, F (outsideLabel j) = outsideLabel (J j)) := by
  let b := ((Equiv.refl (Fin 1)).sumCongr P).sumCongr J
  let F := (labels.symm.trans b).trans labels
  have hf (x : Blocks) : F (labels x) = labels (b x) := by simp [F]
  exact ⟨F,by simpa only [←label_zero] using hf (.inl (.inl 0)),
    fun i => by rw [←label_near,←label_near,hf]; rfl,
    fun j => by rw [←label_out,←label_out,hf]; rfl⟩

/-- Graph-level pins used by the original numbered base and strengthened formulas. -/
structure PinnedRow (B : Fin 17 → Fin 17 → Bool) (s : Nat) (row : CaseRow) (sorted : Bool := true) : Prop where
  anchorOut : ∀ x, B 0 x = decide (0 < x.val ∧ x.val ≤ s)
  anchorIn : ∀ x, B x 0 = decide (s < x.val ∧ x.val ≤ 4)
  arcs : ∀ i j, i ≠ j → B (anchorNeighbor i) (anchorNeighbor j) = decide ((i,j) ∈ row.edges)
  directions : ∀ i, continuationDegree B s i = row.degrees i
  masks : List.ofFn (fun j => maskCode B s (outsideLabel j)) = row.masks
  ties : sorted = true → ∀ i j, i ≤ j → maskCode B s (outsideLabel i) = maskCode B s (outsideLabel j) →
    outD B (outsideLabel i) ≤ outD B (outsideLabel j)

theorem order17_pinned_row {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Bool) (hA : Oclique A) (hn : Fintype.card V = 17)
    (hdA : ∀ v, outD A v + inD A v ≤ 5) :
    ∃ (s idx : Nat) (row : CaseRow) (C : Fin 17 → Fin 17 → Bool),
      (s = 1 ∨ s = 2) ∧ (table s)[idx]? = some row ∧ Oclique C ∧
      (∀ v, v ≠ 0 → outD C v + inD C v = 5) ∧ PinnedRow C s row := by
  obtain ⟨s,B,idx,p,row,hs,hB,hd,hp,hq,_,h⟩ := order17_numbered_case A hA hn hdA
  have s4 : s ≤ 4 := by omega
  have range (j : Fin 12) : 1 ≤ maskCode B s (outsideLabel j) ∧ maskCode B s (outsideLabel j) < 16 := by
    have hr := maskCode_range B hB s4 hp hq (v := outsideLabel j) (by change 5 ≤ j.val+5; omega)
    omega
  have od (j : Fin 12) : outD B (outsideLabel j) ≤ 5 := by
    have := hd (outsideLabel j) (by intro he; have := congrArg Fin.val he; change j.val+5=0 at this; omega)
    have := in_nonneg B (outsideLabel j)
    omega
  obtain ⟨J,hrows,horder⟩ := canonical_columns B hs h range od
  have hp' := h.relabel
  simp only [permittedRelabel,Bool.and_eq_true,decide_eq_true_eq] at hp'
  let P : Equiv.Perm (Fin 4) := Equiv.ofBijective p ⟨hp'.1,Finite.injective_iff_surjective.mp hp'.1⟩
  obtain ⟨F,h0,hNear,hOut⟩ := extend_blocks P.symm J
  let C (x y : Fin 17) := B (F x) (F y)
  have hc : Oclique C := oclique_relabel B F hB
  have hcd (v : Fin 17) (hv : v ≠ 0) : outD C v + inD C v = 5 := by
    rw [(degrees_relabel B F v).1,(degrees_relabel B F v).2]
    exact hd _ fun he => hv (F.injective (he.trans h0.symm))
  have side (i : Fin 4) : (anchorNeighbor (P.symm i)).val ≤ s ↔ (anchorNeighbor i).val ≤ s := by
    have ht := hp'.2 (P.symm i)
    change (P (P.symm i)).val < s ↔ _ at ht
    rw [P.apply_symm_apply] at ht
    change (P.symm i).val+1 ≤ s ↔ i.val+1 ≤ s
    omega
  have region (v : Fin 17) : (0 < (F v).val ∧ (F v).val ≤ s ↔ 0 < v.val ∧ v.val ≤ s) ∧
      (s < (F v).val ∧ (F v).val ≤ 4 ↔ s < v.val ∧ v.val ≤ 4) := by
    obtain ⟨x,rfl⟩ := labels.surjective v
    rcases x with (z | i) | j
    · have e : z = 0 := Subsingleton.elim _ _
      subst z
      rw [label_zero,h0]; simp
    · rw [label_near,hNear]
      have ht := side i
      simp only [anchorNeighbor,Fin.val_mk] at *
      have hlt := (P.symm i).isLt
      omega
    · rw [label_out,hOut]
      change (0 < (J j).val+5 ∧ (J j).val+5 ≤ s ↔ 0 < j.val+5 ∧ j.val+5 ≤ s) ∧
        (s < (J j).val+5 ∧ (J j).val+5 ≤ 4 ↔ s < j.val+5 ∧ j.val+5 ≤ 4)
      omega
  have ho (x) : C 0 x = decide (0 < x.val ∧ x.val ≤ s) := by simp only [C,h0,hp,(region x).1]
  have hi (x) : C x 0 = decide (s < x.val ∧ x.val ≤ 4) := by simp only [C,h0,hq,(region x).2]
  let original (j : Fin 12) : Fin 16 := ⟨maskCode B s (outsideLabel (J j)),(range _).2⟩
  have maskEq (j : Fin 12) : maskCode C s (outsideLabel j) = (maskPerm hs h.relabel (original j)).val := by
    have hr := maskCode_range C hc s4 ho hi (v := outsideLabel j) (by change 5 ≤ j.val+5; omega)
    let m : Fin 16 := ⟨maskCode C s (outsideLabel j),by omega⟩
    have bits : ∀ m n : Fin 16, (∀ i : Fin 4, m.val.testBit i.val = n.val.testBit i.val) → m = n := by decide
    exact congrArg Fin.val (bits m (maskPerm hs h.relabel (original j)) (by
      intro i
      obtain ⟨k,rfl⟩ := P.surjective i
      change (maskCode C s (outsideLabel j)).testBit (p k).val =
        ((maskPerm hs h.relabel (original j)).val).testBit (p k).val
      rw [maskCode_testBit,maskPerm_bit hs h.relabel (original j) k]
      change continuationBit C s (outsideLabel j) (P k) =
        (maskCode B s (outsideLabel (J j))).testBit k.val
      rw [maskCode_testBit]
      have hdir := side (P k)
      rw [P.symm_apply_apply] at hdir
      simp only [continuationBit,C,hNear,hOut,P.symm_apply_apply,hdir]))
  refine ⟨s,idx,row,C,hs,h.address,hc,hcd,ho,hi,?_,?_,?_,?_⟩
  · intro i j hij
    obtain ⟨u,rfl⟩ := P.surjective i
    obtain ⟨v,rfl⟩ := P.surjective j
    have hn' : u ≠ v := fun e => hij (congrArg P e)
    have he := (decode_rowCode hs h.coordinates).1 u v hn'
    simp only [C,hNear,P.symm_apply_apply]
    change B (anchorNeighbor u) (anchorNeighbor v) = decide ((p u,p v) ∈ row.edges)
    by_cases ha : (p u,p v) ∈ row.edges <;>
      cases hb : B (anchorNeighbor u) (anchorNeighbor v) <;> simp_all [internalArc,a]
  · intro i
    obtain ⟨j,rfl⟩ := P.surjective i
    have hdeg := congrFun (List.ofFn_inj.mp h.degrees) j
    change row.degrees (P j) = continuationDegree B s j at hdeg
    have hdir := side (P j)
    rw [P.symm_apply_apply] at hdir
    rw [hdeg]
    simp only [continuationDegree,(degrees_relabel B F _).1,(degrees_relabel B F _).2,
      hNear,P.symm_apply_apply,hdir,C]
  · simpa only [maskEq,maskPerm_val,original] using hrows
  · intro _ i j hij he
    rw [maskEq,maskEq,Fin.val_inj,(maskPerm hs h.relabel).injective.eq_iff] at he
    rw [(degrees_relabel B F _).1,(degrees_relabel B F _).1,hOut,hOut]
    exact horder i j hij (congrArg Fin.val he)

#print axioms order17_pinned_row

end DegreeFiveOClique.Census
