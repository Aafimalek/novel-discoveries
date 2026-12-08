import Marks

/-!
# Splitting the rows-part pair count by rows and phases

`Cut.count (rowsMarks even h) d` is at most a sum over rows `a` of the pairs
inside row `a`, the pairs from row `a` to row `a-1`, and a crude term for longer
jumps, plus four for the final marks. Inside a row the marks are the four
progressions of `Marks.lean`.
-/

namespace Golomb.AW
open Golomb

/-! ## Generic facts on gap lists -/

theorem fromDiffs_ne (x : Nat) (δ : List Nat) : fromDiffs x δ ≠ [] := by
  cases δ <;> simp [fromDiffs]

theorem fromDiffs_split (x : Nat) (u v : List Nat) :
    fromDiffs x (u ++ v) = (fromDiffs x u).dropLast ++ fromDiffs (x + u.sum) v := by
  induction u generalizing x with
  | nil => simp [fromDiffs]
  | cons e u ih =>
    rw [List.cons_append, fromDiffs, ih (x+e), fromDiffs]
    rw [List.dropLast_cons_of_ne_nil (fromDiffs_ne _ _)]
    simp [Nat.add_assoc]

/-- Entries before the last one lie in `[x, x + δ.sum)` when every gap is positive. -/
theorem dropLast_range (x : Nat) (δ : List Nat) (pos : ∀ g ∈ δ, 0 < g) :
    ∀ y ∈ (fromDiffs x δ).dropLast, x ≤ y ∧ y < x + δ.sum := by
  induction δ generalizing x with
  | nil => simp [fromDiffs]
  | cons e δ ih =>
    have he := pos e (by simp)
    intro y hy
    rw [fromDiffs, List.dropLast_cons_of_ne_nil (fromDiffs_ne _ _)] at hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp; omega
    · have := ih (x+e) (fun g hg => pos g (by simp [hg])) y hy
      simp only [List.sum_cons]; omega

theorem fromDiffs_ge' (x : Nat) (δ : List Nat) : ∀ y ∈ fromDiffs x δ, x ≤ y := fromDiffs_ge x δ

theorem blocks_sum (c G s n : Nat) (hn : n ≤ s) : (blocks c G s n).sum = n*(2*G+s+c) := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks, List.sum_append, ih (by omega), Nat.add_mul n 1, Nat.one_mul]
    simp; omega

/-! ## Rows as lists of marks -/

def oddRowGaps (h a : Nat) : List Nat := [h+1] ++ blocks (h+1) (h+1+a) (h+1) a

def evenRowGaps (h a : Nat) : List Nat :=
  blocks (h+1) (h+1+a) (h+1+1) (a-1) ++ [h+1+a, (h+1+1)-a, h+1+a]

theorem oddRowGaps_sum (h a : Nat) (ha : a ≤ h+1) : (oddRowGaps h a).sum = oddLen h a := by
  simp only [oddRowGaps, List.sum_append, blocks_sum _ _ _ _ ha, oddLen]
  rw [show 2*(h+1+a)+(h+1)+(h+1) = 4*h+4+2*a by omega]
  simp

theorem evenRowGaps_sum (h a : Nat) (ha : 1 ≤ a) (ha' : a ≤ h+1) :
    (evenRowGaps h a).sum = evenLen h a := by
  simp only [evenRowGaps, List.sum_append, blocks_sum _ _ _ _ (show a-1 ≤ h+1+1 by omega), evenLen]
  simp
  obtain ⟨b, rfl⟩ : ∃ b, a = b+1 := ⟨a-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show 2*(h+1+(b+1))+(h+1+1)+(h+1) = 4*h+5+2*(b+1) by omega]
  omega

theorem oddRows_succ (h a : Nat) : oddRows (h+1) (a+1) = oddRowGaps h (a+1) ++ oddRows (h+1) a := by
  simp [oddRows, oddRowGaps]

theorem evenRows_succ (h a : Nat) :
    evenRows (h+1) (a+1) = evenRowGaps h (a+1) ++ evenRows (h+1) a := by
  simp [evenRows, evenRowGaps]

theorem oddRowList_perm (h a x : Nat) (ha : a ≤ h) :
    ((fromDiffs x (oddRowGaps h a)).dropLast).Perm (oddRowMarks h a x) := by
  have p := oddRow h a x ha []
  rw [List.append_nil] at p
  change (fromDiffs x (oddRowGaps h a)).Perm _ at p
  have e := fromDiffs_split x (oddRowGaps h a) []
  rw [List.append_nil, oddRowGaps_sum h a (by omega)] at e
  rw [e] at p
  simp only [fromDiffs] at p
  exact (List.perm_append_right_iff _).mp p

theorem evenRowList_perm (h a x : Nat) (ha : 1 ≤ a) (ha' : a ≤ h+1) :
    ((fromDiffs x (evenRowGaps h a)).dropLast).Perm (evenRowMarks h a x) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b+1 := ⟨a-1, by omega⟩
  have p := evenRow h b x ha' []
  rw [List.append_nil] at p
  have g : evenRowGaps h (b+1) = blocks (h+1) (h+1+(b+1)) (h+1+1) b ++
      [h+1+(b+1), (h+1+1)-(b+1), h+1+(b+1)] := by simp [evenRowGaps]
  rw [← g] at p
  have e := fromDiffs_split x (evenRowGaps h (b+1)) []
  rw [List.append_nil, evenRowGaps_sum h (b+1) (by omega) ha'] at e
  rw [e] at p
  simp only [fromDiffs] at p
  exact (List.perm_append_right_iff _).mp p

/-! ## Translation and the row-by-row bound -/

theorem ap_shift (x b s n : Nat) : ap (x + b) s n = (ap b s n).map (· + x) := by
  simp only [ap, List.map_map]
  apply List.map_congr_left; intro i _; simp only [Function.comp_apply]; omega

theorem cross_shift (A B : List Nat) (x d : Nat) :
    cross (A.map (· + x)) (B.map (· + x)) d = cross A B d := by
  unfold cross
  rw [List.countP_map]
  apply List.countP_congr
  intro y _
  simp only [Function.comp_apply, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨z, hz, e⟩; have : z = y + d := by omega
    exact this ▸ hz
  · intro hz; exact ⟨y+d, hz, by omega⟩

theorem oddRowMarks_shift (h a x : Nat) : oddRowMarks h a x = (oddRowMarks h a 0).map (· + x) := by
  simp only [oddRowMarks, ap, List.map_append, List.map_map]
  congr 1; congr 1; congr 1
  all_goals (apply List.map_congr_left; intro i _; simp only [Function.comp_apply]; omega)

theorem evenRowMarks_shift (h a x : Nat) : evenRowMarks h a x = (evenRowMarks h a 0).map (· + x) := by
  simp only [evenRowMarks, ap, List.map_append, List.map_map]
  congr 1; congr 1; congr 1
  all_goals (apply List.map_congr_left; intro i _; simp only [Function.comp_apply]; omega)

def rowWithinO (h a d : Nat) : Nat := cross (oddRowMarks h a 0) (oddRowMarks h a 0) d
def rowAdjO (h a d : Nat) : Nat :=
  if 2 ≤ a then cross (oddRowMarks h a 0) (oddRowMarks h (a-1) (oddLen h a)) d else 0
def rowFarO (h a d : Nat) : Nat :=
  if 2 ≤ a ∧ oddLen h (a-1) ≤ d then (oddRowMarks h a 0).length else 0

def oddRowsBound (h d : Nat) : Nat → Nat
  | 0 => 4
  | a+1 => rowWithinO h (a+1) d + rowAdjO h (a+1) d + rowFarO h (a+1) d + oddRowsBound h d a

theorem blocks_pos (c G s n : Nat) (hn : n < s) (hG : 0 < G) : ∀ g ∈ blocks c G s n, 0 < g := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    intro g hg
    rw [blocks, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ih (by omega) g hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> omega

theorem oddGaps_pos (h a : Nat) (ha : a ≤ h) : ∀ g ∈ oddRowGaps h a, 0 < g := by
  intro g hg
  simp only [oddRowGaps, List.mem_append, List.mem_singleton] at hg
  rcases hg with rfl | hg
  · omega
  · exact blocks_pos _ _ _ _ (by omega) (by omega) g hg

theorem evenGaps_pos (h a : Nat) (ha : 1 ≤ a) (ha' : a ≤ h) : ∀ g ∈ evenRowGaps h a, 0 < g := by
  intro g hg
  simp only [evenRowGaps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | rfl | rfl | rfl
  · exact blocks_pos _ _ _ _ (by omega) (by omega) g hg
  all_goals omega

theorem count_pair_le (x y d : Nat) : Cut.count [x, y] d ≤ 2 := by
  unfold Cut.count; exact List.countP_le_length

theorem cross_le_two (A : List Nat) (z w d : Nat) (nd : A.Nodup) : cross A [z, w] d ≤ 2 := by
  unfold cross
  have : A.countP (fun x => [z, w].contains (x+d)) ≤
      A.countP (fun x => decide (x + d = z)) + A.countP (fun x => decide (x + d = w)) := by
    induction A with
    | nil => simp
    | cons a A ih =>
      have := ih (List.nodup_cons.mp nd).2
      simp only [List.countP_cons, List.contains_cons, List.contains_nil, Bool.or_false,
        beq_iff_eq] at *
      by_cases h1 : a + d = z <;> by_cases h2 : a + d = w <;> simp_all <;> omega
  have one (t : Nat) : A.countP (fun x => decide (x + d = t)) ≤ 1 := by
    clear this
    induction A with
    | nil => simp
    | cons a A ih =>
      obtain ⟨notin, rest⟩ := List.nodup_cons.mp nd
      have := ih rest
      rw [List.countP_cons]
      by_cases e : a + d = t
      · have zero : A.countP (fun x => decide (x + d = t)) = 0 := by
          apply List.countP_eq_zero.mpr
          intro x hx hxt
          have xa : x = a := by simp at hxt; omega
          exact notin (xa ▸ hx)
        simp [e, zero]
      · simp [e]; omega
  have := one z; have := one w; omega

theorem fromDiffs_sorted (x : Nat) (δ : List Nat) (pos : ∀ g ∈ δ, 0 < g) :
    (fromDiffs x δ).Pairwise (· < ·) := by
  induction δ generalizing x with
  | nil => simp [fromDiffs]
  | cons e δ ih =>
    have he := pos e (by simp)
    rw [fromDiffs, List.pairwise_cons]
    refine ⟨fun y hy => ?_, ih (x+e) (fun g hg => pos g (by simp [hg]))⟩
    have := fromDiffs_ge (x+e) δ y hy; omega

theorem rowList_nodup (x : Nat) (δ : List Nat) (pos : ∀ g ∈ δ, 0 < g) :
    ((fromDiffs x δ).dropLast).Nodup :=
  ((fromDiffs_sorted x δ pos).sublist (List.dropLast_sublist _)).imp (fun h => Nat.ne_of_lt h)

theorem oddCount (h a x d : Nat) (ha : a ≤ h) :
    Cut.count (fromDiffs x (oddRows (h+1) a)) d ≤ oddRowsBound h d a := by
  induction a generalizing x with
  | zero =>
    simp only [oddRows, fromDiffs, oddRowsBound]
    have := count_pair_le x (x+(h+1)) d; omega
  | succ a ih =>
    rw [oddRows_succ, fromDiffs_split, oddRowGaps_sum h (a+1) (by omega)]
    have pos := oddGaps_pos h (a+1) ha
    have range := dropLast_range x (oddRowGaps h (a+1)) pos
    rw [oddRowGaps_sum h (a+1) (by omega)] at range
    have perm := oddRowList_perm h (a+1) x ha
    have nd := rowList_nodup x (oddRowGaps h (a+1)) pos
    generalize hL : (fromDiffs x (oddRowGaps h (a+1))).dropLast = L at range perm nd
    have above : ∀ z ∈ fromDiffs (x + oddLen h (a+1)) (oddRows (h+1) a), ∀ l ∈ L, l < z := by
      intro z hz l hl
      have := fromDiffs_ge _ _ z hz; have := (range l hl).2; omega
    have split := count_append_le L _ d above
    have within : Cut.count L d = rowWithinO h (a+1) d := by
      rw [count_eq_cross, cross_perm d perm perm, oddRowMarks_shift, cross_shift]; rfl
    have rest := ih (x + oddLen h (a+1)) (by omega)
    simp only [oddRowsBound]
    cases a with
    | zero =>
      have two : L.countP (fun y => (fromDiffs (x + oddLen h 1) (oddRows (h+1) 0)).contains (y+d)) ≤ 2 := by
        simp only [oddRows, fromDiffs]; exact cross_le_two L _ _ d nd
      simp only [oddRowsBound] at rest
      have cz : Cut.count (fromDiffs (x + oddLen h 1) (oddRows (h+1) 0)) d ≤ 2 := by
        simp only [oddRows, fromDiffs]; exact count_pair_le _ _ _
      simp only [Nat.zero_add] at *
      simp only [rowAdjO, rowFarO, oddRowsBound]
      simp
      omega
    | succ a =>
      have pos' := oddGaps_pos h (a+1) (by omega)
      have range' := dropLast_range (x + oddLen h (a+1+1)) (oddRowGaps h (a+1)) pos'
      have perm' := oddRowList_perm h (a+1) (x + oddLen h (a+1+1)) (by omega)
      have hZ : fromDiffs (x + oddLen h (a+1+1)) (oddRows (h+1) (a+1)) =
          (fromDiffs (x + oddLen h (a+1+1)) (oddRowGaps h (a+1))).dropLast ++
            fromDiffs (x + oddLen h (a+1+1) + oddLen h (a+1)) (oddRows (h+1) a) := by
        rw [oddRows_succ, fromDiffs_split, oddRowGaps_sum h (a+1) (by omega)]
      rw [oddRowGaps_sum h (a+1) (by omega)] at range'
      generalize hL' : (fromDiffs (x + oddLen h (a+1+1)) (oddRowGaps h (a+1))).dropLast = L' at range' perm' hZ
      generalize hZ' : fromDiffs (x + oddLen h (a+1+1) + oddLen h (a+1)) (oddRows (h+1) a) = Z' at hZ
      have adj := cross_append_right L L' Z' d
      have adjEq : cross L L' d = rowAdjO h (a+1+1) d := by
        have e2 : (oddRowMarks h (a+1) 0).map (· + (oddLen h (a+1+1) + x)) =
            ((oddRowMarks h (a+1) 0).map (· + oddLen h (a+1+1))).map (· + x) := by
          rw [List.map_map]; congr 1; funext y; simp only [Function.comp_apply]; omega
        rw [cross_perm d perm perm', oddRowMarks_shift h (a+1+1) x,
          oddRowMarks_shift h (a+1) (x + oddLen h (a+1+1)),
          show x + oddLen h (a+1+1) = oddLen h (a+1+1) + x by omega, e2, cross_shift,
          ← oddRowMarks_shift]
        simp [rowAdjO]
      have far : cross L Z' d ≤ rowFarO h (a+1+1) d := by
        by_cases big : oddLen h (a+1) ≤ d
        · have hl := cross_le_length L Z' d
          have hlen : L.length = (oddRowMarks h (a+1+1) 0).length := by
            rw [perm.length_eq, oddRowMarks_shift h (a+1+1) x, List.length_map]
          simp only [rowFarO, show 2 ≤ a+1+1 by omega, true_and, Nat.add_sub_cancel, big, ite_true]
          omega
        · have zero : cross L Z' d = 0 := by
            apply cross_zero
            intro l hl z hz
            rw [← hZ'] at hz
            have := fromDiffs_ge _ _ z hz; have := (range l hl).2
            right; omega
          omega
      have crossZ : L.countP (fun y => (fromDiffs (x + oddLen h (a+1+1)) (oddRows (h+1) (a+1))).contains (y+d)) ≤
          rowAdjO h (a+1+1) d + rowFarO h (a+1+1) d := by
        rw [hZ]; change cross L (L' ++ Z') d ≤ _; omega
      omega

def rowWithinE (h a d : Nat) : Nat := cross (evenRowMarks h a 0) (evenRowMarks h a 0) d
def rowAdjE (h a d : Nat) : Nat :=
  if 2 ≤ a then cross (evenRowMarks h a 0) (evenRowMarks h (a-1) (evenLen h a)) d else 0
def rowFarE (h a d : Nat) : Nat :=
  if 2 ≤ a ∧ evenLen h (a-1) ≤ d then (evenRowMarks h a 0).length else 0

def evenRowsBound (h d : Nat) : Nat → Nat
  | 0 => 4
  | a+1 => rowWithinE h (a+1) d + rowAdjE h (a+1) d + rowFarE h (a+1) d + evenRowsBound h d a

theorem cross_le_target (A B : List Nat) (d : Nat) (nd : A.Nodup) : cross A B d ≤ B.length := by
  unfold cross
  induction B with
  | nil => simp
  | cons b B ih =>
    have one : A.countP (fun x => decide (x + d = b)) ≤ 1 := by
      clear ih
      induction A with
      | nil => simp
      | cons a A ih2 =>
        obtain ⟨notin, rest⟩ := List.nodup_cons.mp nd
        have := ih2 rest
        rw [List.countP_cons]
        by_cases e : a + d = b
        · have zero : A.countP (fun x => decide (x + d = b)) = 0 := by
            apply List.countP_eq_zero.mpr
            intro x hx hxt
            have xa : x = a := by simp at hxt; omega
            exact notin (xa ▸ hx)
          simp [e, zero]
        · simp [e]; omega
    have split : A.countP (fun x => (b :: B).contains (x+d)) ≤
        A.countP (fun x => decide (x + d = b)) + A.countP (fun x => B.contains (x+d)) := by
      clear ih one
      induction A with
      | nil => simp
      | cons a A ih3 =>
        have := ih3 (List.nodup_cons.mp nd).2
        simp only [List.countP_cons, List.contains_cons] at *
        by_cases h1 : a + d = b <;> by_cases h2 : B.contains (a+d) = true <;> simp_all <;> omega
    simp only [List.length_cons]; omega

theorem evenCount (h a x d : Nat) (ha : a ≤ h) :
    Cut.count (fromDiffs x (evenRows (h+1) a)) d ≤ evenRowsBound h d a := by
  induction a generalizing x with
  | zero =>
    simp only [evenRows, fromDiffs, evenRowsBound]
    have : Cut.count [x] d ≤ 1 := List.countP_le_length
    omega
  | succ a ih =>
    rw [evenRows_succ, fromDiffs_split, evenRowGaps_sum h (a+1) (by omega) (by omega)]
    have pos := evenGaps_pos h (a+1) (by omega) ha
    have range := dropLast_range x (evenRowGaps h (a+1)) pos
    rw [evenRowGaps_sum h (a+1) (by omega) (by omega)] at range
    have perm := evenRowList_perm h (a+1) x (by omega) (by omega)
    have nd := rowList_nodup x (evenRowGaps h (a+1)) pos
    generalize hL : (fromDiffs x (evenRowGaps h (a+1))).dropLast = L at range perm nd
    have above : ∀ z ∈ fromDiffs (x + evenLen h (a+1)) (evenRows (h+1) a), ∀ l ∈ L, l < z := by
      intro z hz l hl
      have := fromDiffs_ge _ _ z hz; have := (range l hl).2; omega
    have split := count_append_le L _ d above
    have within : Cut.count L d = rowWithinE h (a+1) d := by
      rw [count_eq_cross, cross_perm d perm perm, evenRowMarks_shift, cross_shift]; rfl
    have rest := ih (x + evenLen h (a+1)) (by omega)
    simp only [evenRowsBound]
    cases a with
    | zero =>
      have two : L.countP (fun y => (fromDiffs (x + evenLen h 1) (evenRows (h+1) 0)).contains (y+d)) ≤ 2 := by
        simp only [evenRows, fromDiffs]; exact Nat.le_trans (cross_le_target L _ d nd) (by simp)
      simp only [evenRowsBound] at rest
      have cz : Cut.count (fromDiffs (x + evenLen h 1) (evenRows (h+1) 0)) d ≤ 2 := by
        simp only [evenRows, fromDiffs]; exact Nat.le_trans List.countP_le_length (by simp)
      simp only [Nat.zero_add] at *
      simp only [rowAdjE, rowFarE, evenRowsBound]
      simp
      omega
    | succ a =>
      have pos' := evenGaps_pos h (a+1) (by omega) (by omega)
      have range' := dropLast_range (x + evenLen h (a+1+1)) (evenRowGaps h (a+1)) pos'
      have perm' := evenRowList_perm h (a+1) (x + evenLen h (a+1+1)) (by omega) (by omega)
      have hZ : fromDiffs (x + evenLen h (a+1+1)) (evenRows (h+1) (a+1)) =
          (fromDiffs (x + evenLen h (a+1+1)) (evenRowGaps h (a+1))).dropLast ++
            fromDiffs (x + evenLen h (a+1+1) + evenLen h (a+1)) (evenRows (h+1) a) := by
        rw [evenRows_succ, fromDiffs_split, evenRowGaps_sum h (a+1) (by omega) (by omega)]
      rw [evenRowGaps_sum h (a+1) (by omega) (by omega)] at range'
      generalize hL' : (fromDiffs (x + evenLen h (a+1+1)) (evenRowGaps h (a+1))).dropLast = L' at range' perm' hZ
      generalize hZ' : fromDiffs (x + evenLen h (a+1+1) + evenLen h (a+1)) (evenRows (h+1) a) = Z' at hZ
      have adj := cross_append_right L L' Z' d
      have adjEq : cross L L' d = rowAdjE h (a+1+1) d := by
        have e2 : (evenRowMarks h (a+1) 0).map (· + (evenLen h (a+1+1) + x)) =
            ((evenRowMarks h (a+1) 0).map (· + evenLen h (a+1+1))).map (· + x) := by
          rw [List.map_map]; congr 1; funext y; simp only [Function.comp_apply]; omega
        rw [cross_perm d perm perm', evenRowMarks_shift h (a+1+1) x,
          evenRowMarks_shift h (a+1) (x + evenLen h (a+1+1)),
          show x + evenLen h (a+1+1) = evenLen h (a+1+1) + x by omega, e2, cross_shift,
          ← evenRowMarks_shift]
        simp [rowAdjE]
      have far : cross L Z' d ≤ rowFarE h (a+1+1) d := by
        by_cases big : evenLen h (a+1) ≤ d
        · have hl := cross_le_length L Z' d
          have hlen : L.length = (evenRowMarks h (a+1+1) 0).length := by
            rw [perm.length_eq, evenRowMarks_shift h (a+1+1) x, List.length_map]
          simp only [rowFarE, show 2 ≤ a+1+1 by omega, true_and, Nat.add_sub_cancel, big, ite_true]
          omega
        · have zero : cross L Z' d = 0 := by
            apply cross_zero
            intro l hl z hz
            rw [← hZ'] at hz
            have := fromDiffs_ge _ _ z hz; have := (range l hl).2
            right; omega
          omega
      have crossZ : L.countP (fun y => (fromDiffs (x + evenLen h (a+1+1)) (evenRows (h+1) (a+1))).contains (y+d)) ≤
          rowAdjE h (a+1+1) d + rowFarE h (a+1+1) d := by
        rw [hZ]; change cross L (L' ++ Z') d ≤ _; omega
      omega


/-- The row-by-row bound for the rows part of either parity. -/
def rowsPairBound (even : Bool) (h d : Nat) : Nat :=
  if even then evenRowsBound h d h else oddRowsBound h d (h-1)

theorem rowsMarks_count (even : Bool) (h d : Nat) :
    Cut.count (rowsMarks even h) d ≤ rowsPairBound even h d := by
  cases even
  · exact oddCount h (h-1) 0 d (by omega)
  · exact evenCount h h 0 d (by omega)

#print axioms rowsMarks_count

end Golomb.AW
