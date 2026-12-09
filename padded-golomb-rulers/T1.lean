import BandCore

/-!
# The terminal count `t = 1`

For `t = 1` the literal cut word is not covered by `burden_t2`. For even rows
the cut is zero and the holes are the rows-part marks after the first one. For
odd rows the cut moves the top row (all but its last gap) behind the terminal
gap. In both cases the hole pairs are the rows-part pairs plus, for odd rows,
pairs that cross the terminal gap. Two-gap spacing bounds the crossing pairs
and both boundary terms.
-/

namespace Golomb.AW
open Golomb

/-- In a sorted list with two-gap spacing `T`, a window `[X, M]` holds at most
`2((M-X)/T) + 2` entries. -/
theorem window_count (l : List Nat) (sorted : l.Pairwise (· < ·)) (T : Nat) (hT : 0 < T)
    (two : ∀ i (hi : i+2 < l.length), l[i] + T ≤ l[i+2]) (X M : Nat) :
    l.countP (fun x => decide (X ≤ x ∧ x ≤ M)) ≤ 2*((M - X)/T) + 2 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hs⟩ := List.pairwise_cons.mp sorted
    by_cases xX : X ≤ x
    · -- every entry is at least X; count the entries at most M
      have all : ∀ y ∈ x :: l, X ≤ y := by
        intro y hy; simp at hy; rcases hy with rfl | hy
        · exact xX
        · have := hx y hy; omega
      have mono : (x :: l).countP (fun y => decide (X ≤ y ∧ y ≤ M)) ≤
          (x :: l).countP (fun y => decide (y < M + 1)) :=
        List.countP_mono_left (fun y _ hy => by simp at hy ⊢; omega)
      apply Nat.le_trans mono
      apply Classical.byContradiction
      intro big
      obtain ⟨m, hm⟩ : ∃ m, m = (M - X)/T + 1 := ⟨_, rfl⟩
      obtain ⟨hl, lt⟩ := sorted_below (x :: l) sorted (M+1) (2*m) (by omega)
      have pack := manyGaps (x :: l) T two 0 m (by simpa using hl)
      have e : (x :: l)[0+2*m] = (x :: l)[2*m] := by simp
      rw [e] at pack
      have h0 : (x :: l)[0] = x := rfl
      rw [h0] at pack
      have mt : m*T = (M - X)/T*T + T := by rw [hm, Nat.succ_mul]
      have := Nat.lt_div_mul_add (a := M - X) hT
      omega
    · rw [List.countP_cons]
      simp only [xX, false_and, decide_false]
      have := ih hs (fun i hi => by
        have := two (i+1) (by simp; omega)
        simpa using this)
      simpa using this

/-- Pairs inside each part of a concatenation are pairs of the whole. -/
theorem count_append_ge (X Z : List Nat) (d : Nat) :
    Cut.count X d + Cut.count Z d ≤ Cut.count (X ++ Z) d := by
  unfold Cut.count
  rw [List.countP_append]
  have a : X.countP (fun x => X.contains (x+d)) ≤ X.countP (fun x => (X ++ Z).contains (x+d)) :=
    List.countP_mono_left (fun x _ hx => by
      simp only [List.contains_iff_mem, List.mem_append] at hx ⊢; exact Or.inl hx)
  have b : Z.countP (fun x => Z.contains (x+d)) ≤ Z.countP (fun x => (X ++ Z).contains (x+d)) :=
    List.countP_mono_left (fun x _ hx => by
      simp only [List.contains_iff_mem, List.mem_append] at hx ⊢; exact Or.inr hx)
  omega

theorem count_cons_ge (y : Nat) (Z : List Nat) (d : Nat) :
    Cut.count Z d ≤ Cut.count (y :: Z) d := by
  have := count_append_ge [y] Z d
  simp only [List.singleton_append] at this
  omega

/-- Pair count of `fromDiffs x δ` does not depend on `x`. -/
theorem count_fromDiffs (x : Nat) (δ : List Nat) (d : Nat) :
    Cut.count (fromDiffs x δ) d = Cut.count (fromDiffs 0 δ) d := by
  rw [fromDiffs_shift]; exact Cut.translateCount _ _ _

theorem oddRows_long (h : Nat) (hh : 2 ≤ h) :
    2*(cutoff false h - 3) < (rowsOf false h).length := by
  obtain ⟨a, e⟩ : ∃ a, h - 1 = a + 1 := ⟨h-2, by omega⟩
  have pos : 1 ≤ (oddRows (h+1) a).length := by cases a <;> simp [oddRows]
  simp only [rowsOf, Bool.false_eq_true, ite_false, e, oddRows, List.length_append,
    List.length_singleton, blocks_length, cutoff, Nat.add_zero] at pos ⊢
  omega

theorem cutWord_t1 (even : Bool) (h : Nat) :
    cutWord even h 1 =
      (rowsOf even h ++ [cutoff even h]).drop (if even then 0 else 2*(cutoff even h - 3)) ++
      (rowsOf even h ++ [cutoff even h]).take (if even then 0 else 2*(cutoff even h - 3)) := by
  unfold cutWord
  simp only [prefix_eq, List.replicate_one, show ¬ (2 ≤ 1) from by decide, ite_false]

/-- **`t = 1`.** The literal word's burden is the rows-part pair count plus
three spacing terms. -/
theorem burden_t1 (even : Bool) (h d : Nat) (hh : 2 ≤ h) :
    burden (witnessWord even h 1) d ≤
      Cut.count (rowsMarks even h) d + 3*(2*((d-1)/(cutoff even h + 1)) + 2) := by
  let k := cutoff even h
  let w := witnessWord even h 1
  have hk : 5 ≤ k := by simp only [k, cutoff]; split <;> omega
  have ne : w ≠ [] := by
    have sz := literalWitnessSizes even h 1 (by omega) (by omega)
    intro e; have := sz.2.2.1; simp [w, e] at this
  have cert := word_eq_certificate w ne
  have inside : ∀ x ∈ holes w, x < w.length - 1 + 1 := by
    intro x hx; have := holes_lt w x hx; omega
  have sb := sparseBurden_eq (w.length-1) d (holes w) (holes_nodup w) inside
  rw [← cert] at sb
  change burden w d ≤ _
  rw [sb]
  unfold sparseBurden
  have sorted : (holes w).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have two := literalHoleSpacing even h 1 (by omega) (by omega)
  change ∀ i (hi : i+2 < (holes w).length), (holes w)[i] + (k+1) ≤ (holes w)[i+2] at two
  -- left end
  have left := leftPacking (holes w) sorted (k+1) d (by omega) two
  -- right end
  have right : (holes w).countP (fun x => decide (w.length - 1 + 1 - d ≤ x)) ≤
      2*((d-1)/(k+1)) + 2 := by
    have mono : (holes w).countP (fun x => decide (w.length - 1 + 1 - d ≤ x)) ≤
        (holes w).countP (fun x => decide (w.length - 1 + 1 - d ≤ x ∧ x ≤ w.length - 1)) :=
      List.countP_mono_left (fun x hx hy => by
        have := holes_lt w x hx; simp at hy ⊢; omega)
    have win := window_count (holes w) sorted (k+1) (by omega) two (w.length - 1 + 1 - d)
      (w.length - 1)
    have dv : (w.length - 1 - (w.length - 1 + 1 - d)) / (k+1) ≤ (d-1)/(k+1) :=
      Nat.div_le_div_right (by omega)
    omega
  -- pairs
  have pairs : Cut.count (holes w) d ≤ Cut.count (rowsMarks even h) d + (2*((d-1)/(k+1)) + 2) := by
    have pos := cutPos even h 1 (by omega)
    rw [cutWord_t1] at pos
    have wEq : w = materialize ((cutWord even h 1).map (·-1)) := rfl
    cases even
    · -- odd rows: the top row moves behind the terminal gap
      simp only [Bool.false_eq_true, ite_false] at pos
      rw [cutWord_t1] at wEq
      simp only [Bool.false_eq_true, ite_false] at wEq
      let R := rowsOf false h
      let c := 2*(k-3)
      have hc : c = 2*(k-3) := rfl
      have long : c < R.length := oddRows_long h hh
      have lenT : (R.take c).length = c := List.length_take_of_le (by omega)
      have dropEq : (R ++ [k]).drop c = R.drop c ++ [k] :=
        List.drop_append_of_le_length (by omega)
      have takeEq : (R ++ [k]).take c = R.take c := List.take_append_of_le_length (by omega)
      obtain ⟨a, Q', hQ⟩ : ∃ a Q', R.drop c = a :: Q' := by
        cases e : R.drop c with
        | nil =>
          have := congrArg List.length e
          simp only [List.length_drop, List.length_nil] at this; omega
        | cons a Q' => exact ⟨a, Q', rfl⟩
      obtain ⟨P', z, hP⟩ : ∃ P' z, R.take c = P' ++ [z] := by
        rcases List.eq_nil_or_concat (R.take c) with e | ⟨P', z, e⟩
        · have := congrArg List.length e
          simp only [List.length_nil] at this; omega
        · exact ⟨P', z, by rw [e, List.concat_eq_append]⟩
      have RE : R = P' ++ [z] ++ (a :: Q') := by
        rw [← hP, ← hQ]; exact (List.take_append_drop c R).symm
      have cw : (R ++ [k]).drop c ++ (R ++ [k]).take c = a :: ((Q' ++ [k] ++ P') ++ [z]) := by
        rw [dropEq, takeEq, hQ, hP]; simp
      change (rowsOf false h ++ [cutoff false h]).drop (2*(cutoff false h - 3)) ++
        (rowsOf false h ++ [cutoff false h]).take (2*(cutoff false h - 3)) = _ at cw
      rw [cw] at pos wEq
      have hEq : holes w = fromDiffs (a-1) Q' ++ fromDiffs (a - 1 + Q'.sum + k) P' := by
        rw [wEq, holes_gaps _ _ _ (fun g hg => by have := (pos g hg).1; omega)]
        rw [List.append_assoc, fromDiffs_append]
        simp [fromDiffs]
      -- the rows-part pairs dominate the pairs inside each part
      have Ysplit : Cut.count (fromDiffs 0 P') d + Cut.count (fromDiffs 0 Q') d ≤
          Cut.count (rowsMarks false h) d := by
        have e : rowsMarks false h = fromDiffs 0 P' ++
            ((P'.sum + z) :: fromDiffs (P'.sum + z + a) Q') := by
          change fromDiffs 0 R = _
          rw [RE, List.append_assoc, fromDiffs_append]
          simp [fromDiffs]
        rw [e]
        have := count_append_ge (fromDiffs 0 P') ((P'.sum + z) :: fromDiffs (P'.sum + z + a) Q') d
        have := count_cons_ge (P'.sum + z) (fromDiffs (P'.sum + z + a) Q') d
        rw [count_fromDiffs] at *
        omega
      -- the hole list splits at the terminal gap
      have above : ∀ τ ∈ fromDiffs (a - 1 + Q'.sum + k) P', ∀ y ∈ fromDiffs (a-1) Q', y < τ := by
        intro τ hτ y hy
        have := fromDiffs_ge _ _ τ hτ
        have := fromDiffs_le _ _ y hy
        omega
      have split := count_append_le _ _ d above
      rw [count_fromDiffs (a-1), count_fromDiffs (a - 1 + Q'.sum + k)] at split
      -- crossing pairs lie in a window of width d - k below the gap
      have cross : (fromDiffs (a-1) Q').countP
          (fun y => (fromDiffs (a - 1 + Q'.sum + k) P').contains (y+d)) ≤ 2*((d-1)/(k+1)) + 2 := by
        have m1 : (fromDiffs (a-1) Q').countP
            (fun y => (fromDiffs (a - 1 + Q'.sum + k) P').contains (y+d)) ≤
            (fromDiffs (a-1) Q').countP
              (fun y => decide (a - 1 + Q'.sum + k - d ≤ y ∧ y ≤ a - 1 + Q'.sum)) :=
          List.countP_mono_left (fun y hy hit => by
            simp only [List.contains_iff_mem] at hit
            have := fromDiffs_ge _ _ _ hit
            have := fromDiffs_le _ _ y hy
            simp; omega)
        have m2 : (fromDiffs (a-1) Q').countP
              (fun y => decide (a - 1 + Q'.sum + k - d ≤ y ∧ y ≤ a - 1 + Q'.sum)) ≤
            (holes w).countP
              (fun y => decide (a - 1 + Q'.sum + k - d ≤ y ∧ y ≤ a - 1 + Q'.sum)) := by
          rw [hEq, List.countP_append]; omega
        have win := window_count (holes w) sorted (k+1) (by omega) two
          (a - 1 + Q'.sum + k - d) (a - 1 + Q'.sum)
        have dv : (a - 1 + Q'.sum - (a - 1 + Q'.sum + k - d)) / (k+1) ≤ (d-1)/(k+1) :=
          Nat.div_le_div_right (by omega)
        omega
      rw [hEq]
      omega
    · -- even rows: no rotation
      simp only [ite_true, List.drop_zero, List.take_zero, List.append_nil] at pos
      rw [cutWord_t1] at wEq
      simp only [ite_true, List.drop_zero, List.take_zero, List.append_nil] at wEq
      obtain ⟨a, δ, hR⟩ : ∃ a δ, rowsOf true h = a :: δ := by
        cases e : rowsOf true h with
        | nil =>
          obtain ⟨b, hb⟩ : ∃ b, h = b + 1 := ⟨h-1, by omega⟩
          simp [rowsOf, hb, evenRows] at e
        | cons a δ => exact ⟨a, δ, rfl⟩
      rw [hR] at pos wEq
      have hEq : holes w = fromDiffs (a-1) δ := by
        rw [wEq]
        exact holes_gaps a (cutoff true h) δ (fun g hg => by
          have := (pos g (by simpa using hg)).1; omega)
      have e : rowsMarks true h = 0 :: fromDiffs a δ := by
        change fromDiffs 0 (rowsOf true h) = _
        rw [hR]; simp [fromDiffs]
      rw [hEq, e, count_fromDiffs]
      have := count_cons_ge 0 (fromDiffs a δ) d
      rw [count_fromDiffs] at this
      omega
  have lq : (d-1)/(k+1) = (d-1)/(cutoff even h + 1) := rfl
  change Cut.count (holes w) d + _ + _ ≤ _
  omega

#print axioms burden_t1

/-- `t = 1` from a band certificate. -/
theorem t1_of_bnd (even : Bool) (h d : Nat) (hh : 2 ≤ h) (hd : cutoff even h ≤ d)
    (H : rowsPairBound even h d + bnd even h d + 1 < d) :
    burden (witnessWord even h 1) d + 1 < d := by
  have b := burden_t1 even h d hh
  have c := rowsMarks_count even h d
  have k5 : 5 ≤ cutoff even h := by unfold cutoff; split <;> omega
  -- (d-1)/(k+1) ≤ (d-k)/(k+1) + 1 and (d-k)/(k+1) + 1 ≤ d/k
  have q1 : (d-1)/(cutoff even h + 1) ≤ (d - cutoff even h)/(cutoff even h + 1) + 1 := by
    have a := Nat.lt_div_mul_add (a := d - cutoff even h) (b := cutoff even h + 1) (by omega)
    apply div_le_of _ _ _ (by omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    generalize (d - cutoff even h) / (cutoff even h + 1) = p at a ⊢
    omega
  have q2 : (d - cutoff even h)/(cutoff even h + 1) + 1 ≤ d / cutoff even h := by
    have a := Nat.div_mul_le_self (d - cutoff even h) (cutoff even h + 1)
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.add_mul, Nat.one_mul]
    have : (d - cutoff even h) / (cutoff even h + 1) * cutoff even h ≤
        (d - cutoff even h) / (cutoff even h + 1) * (cutoff even h + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  unfold bnd at H
  generalize d / cutoff even h = q at H q2
  generalize (d - cutoff even h)/(cutoff even h + 1) = p at H q1 q2
  generalize (d-1)/(cutoff even h + 1) = q' at b q1
  generalize (if d % cutoff even h = 0 then (cutoff even h - 3) - q else 0) = B at H
  omega

#print axioms t1_of_bnd

end Golomb.AW
