import RowSums

/-!
# The boundary terms of `rowsBound`

Bounds, in terms of `d` and the cutoff `k`, for the terms of `rowsBound` other
than the rows-part pair count: marks near the left and right ends (two-gap
spacing) and pairs into the terminal marks (one per multiple of `k`).
-/

namespace Golomb.AW
open Golomb

theorem holes_gaps (a z : Nat) (δ : List Nat) (pos : ∀ g ∈ a :: (δ ++ [z]), 1 ≤ g) :
    holes (materialize ((a :: (δ ++ [z])).map (·-1))) = fromDiffs (a-1) δ := by
  have hp := holePositions ((a :: (δ ++ [z])).map (·-1)) 0
  simp only [Nat.zero_add, List.map_id'] at hp
  rw [hp, List.map_cons, positions_fromDiffs 0 (a-1) _ (by simp), Nat.zero_add, List.map_append]
  simp only [List.map_cons, List.map_nil, List.dropLast_concat]
  rw [pred_succ_map δ (fun g hg => pos g (by simp [hg]))]

/-- At `t = 2` the holes are the rows-part marks shifted by `k - 1`. -/
theorem holes_t2 (even : Bool) (h : Nat) (hh : 1 ≤ h) :
    holes (witnessWord even h 2) = (rowsMarks even h).map (· + (cutoff even h - 1)) := by
  have pos := cutPos even h 2 hh
  rw [cutWord_t2 even h 2 (by omega)] at pos
  have wEq : witnessWord even h 2 = materialize ((cutoff even h :: ((rowsOf even h ++
      List.replicate (2-2) (cutoff even h)) ++ [cutoff even h])).map (·-1)) := by
    unfold witnessWord runLengths; rw [cutWord_t2 even h 2 (by omega)]
  rw [wEq, holes_gaps _ _ _ (fun g hg => by have := (pos g hg).1; omega)]
  rw [show 2-2 = 0 from rfl, List.replicate_zero, List.append_nil, fromDiffs_shift]
  rfl

theorem rowsMarks_sorted (even : Bool) (h : Nat) (hh : 1 ≤ h) :
    (rowsMarks even h).Pairwise (· < ·) := by
  have s := (List.pairwise_lt_range (n := (witnessWord even h 2).length)).filter
    (fun i => (witnessWord even h 2)[i]? == some false)
  change (holes (witnessWord even h 2)).Pairwise _ at s
  rw [holes_t2 even h hh, List.pairwise_map] at s
  exact s.imp (fun h => by omega)

theorem rowsMarks_spacing (even : Bool) (h : Nat) (hh : 1 ≤ h) :
    ∀ i (hi : i + 2 < (rowsMarks even h).length),
      (rowsMarks even h)[i] + (cutoff even h + 1) ≤ (rowsMarks even h)[i+2] := by
  intro i hi
  have sp := literalHoleSpacing even h 2 hh (by omega)
  simp only [holes_t2 even h hh] at sp
  have := sp i (by simpa using hi)
  simp only [List.getElem_map] at this
  omega

/-- Entries at least `X` in a sorted list with two-gap spacing `T`, all at most `M`. -/
theorem rightPacking (l : List Nat) (sorted : l.Pairwise (· < ·)) (T X M : Nat) (hT : 0 < T)
    (two : ∀ i (hi : i+2 < l.length), l[i] + T ≤ l[i+2]) (top : ∀ x ∈ l, x ≤ M) :
    l.countP (fun x => decide (X ≤ x)) ≤ 2*((M - X)/T) + 2 := by
  -- the entries at least X form a suffix
  have suffix : ∀ c, c < l.countP (fun x => decide (X ≤ x)) →
      ∃ hc : l.length - 1 - c < l.length, X ≤ l[l.length - 1 - c] := by
    intro c hc
    induction l generalizing c with
    | nil => simp at hc
    | cons x l ih =>
      obtain ⟨hx, hs⟩ := List.pairwise_cons.mp sorted
      by_cases xX : X ≤ x
      · -- every entry is at least X
        have all : ∀ y ∈ x :: l, X ≤ y := by
          intro y hy; simp at hy; rcases hy with rfl | hy
          · exact xX
          · have := hx y hy; omega
        have len := List.countP_le_length (p := fun x => decide (X ≤ x)) (l := x :: l)
        refine ⟨by simp; omega, ?_⟩
        exact all _ (List.getElem_mem _)
      · rw [List.countP_cons] at hc
        simp only [xX, decide_false] at hc
        have hc' : c < l.countP (fun x => decide (X ≤ x)) := by simpa using hc
        obtain ⟨hl, v⟩ := ih hs (fun i hi => two (i+1) (by simp; omega))
          (fun y hy => top y (by simp [hy])) c hc'
        have e : (x :: l).length - 1 - c = (l.length - 1 - c) + 1 := by
          have := List.countP_le_length (p := fun x => decide (X ≤ x)) (l := l); simp; omega
        refine ⟨by simp; omega, ?_⟩
        simp only [e, List.getElem_cons_succ]; exact v
  apply Classical.byContradiction
  intro big
  obtain ⟨m, hm⟩ : ∃ m, m = (M - X)/T + 1 := ⟨_, rfl⟩
  obtain ⟨hc, v⟩ := suffix (2*m) (by omega)
  have len := List.countP_le_length (p := fun x => decide (X ≤ x)) (l := l)
  have pack := manyGaps l T two (l.length - 1 - 2*m) m (by omega)
  have e : l.length - 1 - 2*m + 2*m = l.length - 1 := by omega
  simp only [e] at pack
  have t := top _ (List.getElem_mem (show l.length - 1 < l.length by omega))
  have mt : m*T = (M - X)/T*T + T := by rw [hm, Nat.succ_mul]
  have := Nat.lt_div_mul_add (a := M - X) hT
  omega

theorem nodup_map_inj (L : List Nat) (f : Nat → Nat) (nd : L.Nodup)
    (inj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨notin, rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih rest (fun a ha b hb e => inj a (by simp [ha]) b (by simp [hb]) e)⟩
    intro hm
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
    have := inj y (by simp [hy]) x (by simp) e
    exact notin (this ▸ hy)

theorem countP_le_of_inj (X : List Nat) (P : Nat → Bool) (f : Nat → Nat) (N : Nat) (nd : X.Nodup)
    (hf : ∀ x ∈ X, P x = true → f x < N)
    (inj : ∀ x ∈ X, ∀ y ∈ X, P x = true → P y = true → f x = f y → x = y) :
    X.countP P ≤ N := by
  rw [List.countP_eq_length_filter]
  have nd' : ((X.filter P).map f).Nodup := by
    apply nodup_map_inj _ _ (nd.filter _)
    intro x hx y hy e
    simp only [List.mem_filter] at hx hy
    exact inj x hx.1 y hy.1 hx.2 hy.2 e
  have sub : (X.filter P).map f ⊆ List.range N := by
    intro y hy
    simp only [List.mem_map, List.mem_filter] at hy
    obtain ⟨x, ⟨hx, px⟩, rfl⟩ := hy
    exact List.mem_range.mpr (hf x hx px)
  have := nd'.length_le_of_subset sub
  simpa using this

theorem rowsMarks_le (even : Bool) (h : Nat) : ∀ y ∈ rowsMarks even h, y ≤ rowsLen even h := by
  intro y hy
  have := fromDiffs_le 0 (rowsOf even h) y hy
  simp only [rowsLen]; omega

theorem rowsMarks_nodup (even : Bool) (h : Nat) (hh : 1 ≤ h) : (rowsMarks even h).Nodup :=
  (rowsMarks_sorted even h hh).imp (fun h => Nat.ne_of_lt h)

/-- Marks within `d` of the left end. -/
theorem leftTerm (even : Bool) (h d : Nat) (hh : 1 ≤ h) (hd : cutoff even h ≤ d) :
    (rowsMarks even h).countP (fun y => decide (y + (cutoff even h - 1) < d)) ≤
      2*((d - cutoff even h)/(cutoff even h + 1)) + 2 := by
  have lp := leftPacking (rowsMarks even h) (rowsMarks_sorted even h hh) (cutoff even h + 1)
    (d - (cutoff even h - 1)) (by omega) (rowsMarks_spacing even h hh)
  have e : (rowsMarks even h).countP (fun y => decide (y + (cutoff even h - 1) < d)) =
      (rowsMarks even h).countP (fun y => decide (y < d - (cutoff even h - 1))) := by
    apply List.countP_congr; intro y _
    by_cases hc : y + (cutoff even h - 1) < d <;> simp [hc] <;> omega
  rw [e]
  have e2 : d - (cutoff even h - 1) - 1 = d - cutoff even h := by
    have : 1 ≤ cutoff even h := by unfold cutoff; split <;> omega
    omega
  rw [e2] at lp
  exact lp

/-- Marks within `d - k` of the right end. -/
theorem rightTerm (even : Bool) (h d : Nat) (hh : 1 ≤ h) (hd : cutoff even h ≤ d) :
    (rowsMarks even h).countP (fun y => decide (rowsLen even h + cutoff even h ≤ y + d)) ≤
      2*((d - cutoff even h)/(cutoff even h + 1)) + 2 := by
  by_cases big : rowsLen even h + cutoff even h ≤ d
  · -- then the bound still holds crudely: every mark counts, but this case does not occur
    -- for the distances we use; bound by packing with X = 0
    have rp := rightPacking (rowsMarks even h) (rowsMarks_sorted even h hh) (cutoff even h + 1) 0
      (rowsLen even h) (by omega) (rowsMarks_spacing even h hh) (rowsMarks_le even h)
    have le : (rowsMarks even h).countP (fun y => decide (rowsLen even h + cutoff even h ≤ y + d)) ≤
        (rowsMarks even h).countP (fun y => decide (0 ≤ y)) := List.countP_mono_left (by simp)
    have dv : rowsLen even h / (cutoff even h + 1) ≤ (d - cutoff even h) / (cutoff even h + 1) :=
      Nat.div_le_div_right (by omega)
    simp only [Nat.sub_zero] at rp
    omega
  · have rp := rightPacking (rowsMarks even h) (rowsMarks_sorted even h hh) (cutoff even h + 1)
      (rowsLen even h + cutoff even h - d) (rowsLen even h) (by omega) (rowsMarks_spacing even h hh)
      (rowsMarks_le even h)
    have e : (rowsMarks even h).countP (fun y => decide (rowsLen even h + cutoff even h ≤ y + d)) =
        (rowsMarks even h).countP (fun y => decide (rowsLen even h + cutoff even h - d ≤ y)) := by
      apply List.countP_congr; intro y _
      by_cases hc : rowsLen even h + cutoff even h ≤ y + d <;> simp [hc] <;> omega
    rw [e]
    have e2 : rowsLen even h - (rowsLen even h + cutoff even h - d) = d - cutoff even h := by omega
    rw [e2] at rp
    exact rp

/-- Pairs from the rows part into the terminal marks: one per multiple of `k` up to `d`. -/
theorem termTerm (even : Bool) (h d : Nat) (hh : 1 ≤ h) :
    (rowsMarks even h).countP (fun y =>
      (termMarks (rowsLen even h) (cutoff even h) (cutoff even h - 3)).contains (y+d)) ≤
      d / cutoff even h := by
  have hk : 0 < cutoff even h := by unfold cutoff; split <;> omega
  apply countP_le_of_inj _ _ (fun y => (y + d - rowsLen even h) / cutoff even h - 1) _
    (rowsMarks_nodup even h hh)
  · intro y hy hit
    simp only [List.contains_iff_mem] at hit
    obtain ⟨j, _, e⟩ := mem_termMarks hit
    have yl := rowsMarks_le even h y hy
    have q : (y + d - rowsLen even h) / cutoff even h = j + 1 := by
      rw [show y + d - rowsLen even h = (j+1) * cutoff even h by omega, Nat.mul_div_cancel _ hk]
    rw [q, Nat.add_sub_cancel]
    have : (j+1) * cutoff even h ≤ d := by omega
    have := (Nat.le_div_iff_mul_le hk).mpr this
    omega
  · intro x hxm y hym hx hy hxy
    simp only [List.contains_iff_mem] at hx hy
    obtain ⟨j, _, ex⟩ := mem_termMarks hx
    obtain ⟨j', _, ey⟩ := mem_termMarks hy
    have xl := rowsMarks_le even h x hxm
    have yl := rowsMarks_le even h y hym
    have qx : (x + d - rowsLen even h) / cutoff even h = j + 1 := by
      rw [show x + d - rowsLen even h = (j+1) * cutoff even h by omega, Nat.mul_div_cancel _ hk]
    have qy : (y + d - rowsLen even h) / cutoff even h = j' + 1 := by
      rw [show y + d - rowsLen even h = (j'+1) * cutoff even h by omega, Nat.mul_div_cancel _ hk]
    have hxy' : (x + d - rowsLen even h) / cutoff even h - 1 =
        (y + d - rowsLen even h) / cutoff even h - 1 := hxy
    rw [qx, qy] at hxy'
    have : j = j' := by omega
    subst this
    omega

/-- `rowsBound` in terms of the rows-part pair bound and explicit boundary terms. -/
theorem rowsBound_le (even : Bool) (h d : Nat) (hh : 1 ≤ h) (hd : cutoff even h ≤ d) :
    rowsBound even h d ≤ rowsPairBound even h d + d / cutoff even h +
      (if d % cutoff even h = 0 then (cutoff even h - 3) - d / cutoff even h else 0) +
      (2*((d - cutoff even h)/(cutoff even h + 1)) + 2) + min (cutoff even h - 3) (d / cutoff even h) +
      (2*((d - cutoff even h)/(cutoff even h + 1)) + 2) := by
  unfold rowsBound
  have c := rowsMarks_count even h d
  have t := termTerm even h d hh
  have l := leftTerm even h d hh hd
  have r := rightTerm even h d hh hd
  omega

#print axioms rowsBound_le

end Golomb.AW
