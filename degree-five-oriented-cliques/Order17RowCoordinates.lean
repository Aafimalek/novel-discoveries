import Order17TableCover

namespace DegreeFiveOClique.Census

private theorem same_coordinates {α β : Type*} (axes : List α) (f g : α → β)
    (left right : List β) (he : axes.map f ++ left = axes.map g ++ right) :
    (∀ a ∈ axes, f a = g a) ∧ left = right := by
  induction axes with
  | nil => simpa using he
  | cons a tail ih =>
    simp only [List.map_cons,List.cons_append,List.cons.injEq] at he
    obtain ⟨hh,ht⟩ := ih he.2
    exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ he.1) (hh x), ht⟩

private def rowValue (row : CaseRow) (p : Relabel) : Coordinate → Nat
  | .arc i j => if (p i,p j) ∈ row.edges then 1 else 0
  | .mask m => row.masks.count (relabelMask p m.val)

/-- Equality of the full census code pins each distinct internal arc,
each multi-hit column count and all four singleton counts. -/
theorem decode_rowCode {s E M row p} (hs : s = 1 ∨ s = 2)
    (h : rowCode s row p = censusCode s E M) :
    (∀ i j, i ≠ j → (E i j).toNat = if (p i,p j) ∈ row.edges then 1 else 0) ∧
    (∀ m : Fin 16, m.val ∈ [3,5,6,7,9,10,11,12,13,14,15] →
      (M m).toNat = row.masks.count (relabelMask p m.val)) ∧
    (∀ i : Fin 4, singles M i = row.masks.count (2^(p i).val)) := by
  have eq := same_coordinates (axes s) (fun x => rowValue row p x.2)
    (fun x => coordinateValue E M x.2)
    (List.ofFn (fun i : Fin 4 => row.masks.count (2^(p i).val)))
    (List.ofFn (singles M)) h
  have arc_schema : ∀ i j : Fin 4, i ≠ j → Coordinate.arc i j ∈ (axes s).map Prod.snd := by
    rcases hs with rfl | rfl <;> decide
  have mask_schema : ∀ m : Fin 16, m.val ∈ [3,5,6,7,9,10,11,12,13,14,15] →
      Coordinate.mask m ∈ (axes s).map Prod.snd := by
    rcases hs with rfl | rfl <;> decide
  have coord (c : Coordinate) (hc : c ∈ (axes s).map Prod.snd) :
      coordinateValue E M c = rowValue row p c := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    exact (eq.1 x hx).symm
  exact ⟨fun i j hij => coord _ (arc_schema i j hij),
    fun m hm => coord _ (mask_schema m hm),
    fun i => congrFun (List.ofFn_inj.mp eq.2).symm i⟩

/-- All row masks have the promised twelve sorted entries in 1–15.
This check applies to the very arrays addressed by the archive indices. -/
def validRow (r : CaseRow) : Bool :=
  decide (r.masks.length = 12) && r.masks.all (fun m => decide (1 ≤ m ∧ m < 16)) &&
    decide (r.masks.Pairwise (· ≤ ·))

theorem table_rows_valid {s idx : Nat} {row : CaseRow} (hs : s = 1 ∨ s = 2)
    (h : (table s)[idx]? = some row) : validRow row = true := by
  have checked : (table s).toList.all validRow = true := by
    rcases hs with rfl | rfl <;> decide +kernel
  apply List.all_eq_true.mp checked
  exact List.mem_of_getElem? (by simpa using h)

end DegreeFiveOClique.Census
