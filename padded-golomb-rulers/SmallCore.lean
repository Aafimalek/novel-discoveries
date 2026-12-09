import T1
import PackedHistogram

/-!
# Kernel-checked pair counts for intermediate heights

For `16 ≤ h ≤ 59` the inequality is checked by computation. The pair counts
`Cut.count (rowsMarks even h) d` for every `d` come from one big-integer
product: with `B = 2^w`, the number `Σ_y B^y` times `Σ_y B^(W-y)` has, at
digit `W - d`, exactly the number of pairs at distance `d`. Shifts build the
packed numbers, so the kernel only multiplies and shifts large naturals.
-/

namespace Golomb.AW
open Golomb

/-- `Σ_{x ∈ xs} 2^(w x)`, built with shifts. -/
def pk (w : Nat) (xs : List Nat) : Nat := (xs.map (fun x => 1 <<< (w*x))).sum

theorem pk_pow (w : Nat) (xs : List Nat) : pk w xs = (xs.map (fun x => (2^w)^x)).sum := by
  unfold pk; congr 1; apply List.map_congr_left; intro x _
  rw [Nat.one_shiftLeft, Nat.pow_mul]

theorem packCounts_sum (B : Nat) (es : List Nat) :
    packCounts B es = (es.map (fun e => B^e)).sum := by
  rw [List.sum_eq_foldl, List.foldl_map]; rfl

theorem mul_sum_pow (B x : Nat) (ys : List Nat) :
    B^x * (ys.map (fun y => B^y)).sum = (ys.map (fun y => B^(x + y))).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih, Nat.pow_add]

/-- Product of packed sums: exponents add. -/
theorem sum_pow_mul (B : Nat) (xs ys : List Nat) :
    (xs.map (fun x => B^x)).sum * (ys.map (fun y => B^y)).sum =
      ((xs.flatMap (fun x => ys.map (x + ·))).map (fun e => B^e)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      Nat.add_mul, ih, mul_sum_pow, List.map_map]
    rfl

theorem sum_ite_countP (X Y : List Nat) (d : Nat) :
    (X.map (fun x => if x + d ∈ Y then 1 else 0)).sum = X.countP (fun x => Y.contains (x+d)) := by
  induction X with
  | nil => simp
  | cons x X ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons, List.contains_iff_mem]
    by_cases m : x + d ∈ Y <;> simp [m] <;> omega

/-- Pairs from the digit at `W - d`. -/
theorem count_pairSums (Y : List Nat) (W d : Nat) (nd : Y.Nodup) (le : ∀ y ∈ Y, y ≤ W)
    (hd : d ≤ W) :
    (Y.flatMap (fun x => (Y.map (fun y => W - y)).map (x + ·))).count (W - d) = Cut.count Y d := by
  rw [List.count_flatMap]
  unfold Cut.count
  rw [← sum_ite_countP]
  congr 1
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply]
  rw [List.map_map]
  unfold List.count
  rw [List.countP_map]
  have e : Y.countP ((fun y => y == W - d) ∘ ((x + ·) ∘ (fun y => W - y))) =
      Y.countP (fun y => y == x + d) := by
    apply List.countP_congr
    intro y hy
    have := le y hy
    have := le x hx
    simp only [Function.comp_apply, beq_iff_eq]
    omega
  rw [e]
  have := List.Nodup.count (a := x + d) nd
  unfold List.count at this
  exact this

/-- Every exponent occurs at most `|Y|` times. -/
theorem count_pairSums_le (Y : List Nat) (W j : Nat) (nd : Y.Nodup) (le : ∀ y ∈ Y, y ≤ W) :
    (Y.flatMap (fun x => (Y.map (fun y => W - y)).map (x + ·))).count j ≤ Y.length := by
  rw [List.count_flatMap]
  have one : ∀ x ∈ Y, ((fun x => List.count j ((Y.map (fun y => W - y)).map (x + ·)))) x ≤ 1 := by
    intro x _
    simp only
    rw [List.map_map]
    have nd' := nodup_map_inj Y ((x + ·) ∘ (fun y => W - y)) nd (by
      intro a ha b hb e
      have := le a ha; have := le b hb
      simp only [Function.comp_apply] at e
      omega)
    rw [List.Nodup.count nd']
    split <;> omega
  have gen : ∀ (f : Nat → Nat) (X : List Nat), (∀ x ∈ X, f x ≤ 1) → (X.map f).sum ≤ X.length := by
    intro f X hX
    induction X with
    | nil => simp
    | cons x X ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hX x (by simp)
      have := ih (fun z hz => hX z (by simp [hz]))
      omega
  have := gen _ Y one
  simpa [Function.comp_def] using this

/-- Packed marks after the first, from a gap list, by halving. -/
def packGaps (w : Nat) : Nat → List Nat → Nat × Nat
  | 0, gs => (pk w (fromDiffs 0 gs).tail, gs.sum)
  | fuel+1, gs =>
    if gs.length ≤ 1 then (pk w (fromDiffs 0 gs).tail, gs.sum) else
    let n := gs.length / 2
    let p := packGaps w fuel (gs.take n)
    let q := packGaps w fuel (gs.drop n)
    (p.1 + (q.1 <<< (w*p.2)), p.2 + q.2)

theorem pk_append (w : Nat) (xs ys : List Nat) : pk w (xs ++ ys) = pk w xs + pk w ys := by
  simp [pk, List.map_append, List.sum_append]

theorem pk_shift (w c : Nat) (xs : List Nat) : pk w (xs.map (· + c)) = pk w xs <<< (w*c) := by
  rw [pk_pow, pk_pow, Nat.shiftLeft_eq, List.map_map]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
    rw [ih, Nat.add_mul, Nat.pow_add, ← Nat.pow_mul 2 w c]

theorem fromDiffs_tail_append (u v : List Nat) :
    (fromDiffs 0 (u ++ v)).tail = (fromDiffs 0 u).tail ++ ((fromDiffs 0 v).tail.map (· + u.sum)) := by
  rw [fromDiffs_append, fromDiffs_head 0 u, List.cons_append, List.tail_cons, fromDiffs_shift]
  congr 1
  cases v with
  | nil => simp [fromDiffs]
  | cons g v =>
    simp only [fromDiffs, List.tail_cons, List.map_cons, Nat.zero_add]
    rw [fromDiffs_shift (u.sum + g), fromDiffs_shift g, List.map_map]
    congr 1; funext x; simp only [Function.comp_apply]; omega

theorem packGaps_eq (w fuel : Nat) (gs : List Nat) :
    packGaps w fuel gs = (pk w (fromDiffs 0 gs).tail, gs.sum) := by
  induction fuel generalizing gs with
  | zero => rfl
  | succ fuel ih =>
    unfold packGaps
    split
    · rfl
    · simp only [ih]
      have e := fromDiffs_tail_append (gs.take (gs.length / 2)) (gs.drop (gs.length / 2))
      rw [List.take_append_drop] at e
      rw [e, pk_append, pk_shift]
      have s := congrArg List.sum (List.take_append_drop (gs.length / 2) gs)
      rw [List.sum_append] at s
      rw [s]

/-- Reversing the gaps reflects the marks. -/
theorem fromDiffs_reverse (gs : List Nat) :
    fromDiffs 0 gs.reverse = ((fromDiffs 0 gs).map (fun y => gs.sum - y)).reverse := by
  induction gs with
  | nil => simp [fromDiffs]
  | cons g gs ih =>
    have le := fromDiffs_le 0 gs
    rw [List.reverse_cons, fromDiffs_append, ih]
    simp only [List.sum_reverse, fromDiffs, List.tail_cons, List.map_cons, List.reverse_cons,
      List.sum_cons, Nat.zero_add]
    rw [fromDiffs_shift g gs, List.map_map]
    congr 2
    · apply List.map_congr_left
      intro y hy
      have := le y hy
      simp only [Function.comp_apply]
      omega
    · omega

theorem pk_reverse (w : Nat) (xs : List Nat) : pk w xs.reverse = pk w xs := by
  simp [pk, List.map_reverse, List.sum_reverse]

/-- Digits of a window of a packed number. -/
theorem window_digit (a B m n k : Nat) (hB : 0 < B) (hk : k ≤ n) :
    (a / B^m % B^(n+1)) / B^k % B = a / B^(m+k) % B := by
  rw [Nat.pow_add B m k, ← Nat.div_div_eq_div_mul]
  generalize a / B^m = a'
  have split : B^(n+1) = B^k * (B * B^(n-k)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have pk0 : 0 < B^k := Nat.pow_pos hB
  have e : a' / B^k = a' % B^(n+1) / B^k + B * (B^(n-k) * (a' / B^(n+1))) := by
    conv => lhs; rw [← Nat.mod_add_div a' (B^(n+1))]
    rw [split, Nat.mul_assoc, Nat.add_mul_div_left _ _ pk0, Nat.mul_assoc]
  rw [e, Nat.add_mul_mod_self_left]

/-- Digit width for a gap list. -/
def packW (gs : List Nat) : Nat := Nat.log2 (gs.length + 1) + 1

/-- Digits `W - D .. W` of the pair product. -/
def pairWindow (gs : List Nat) (D : Nat) : Nat :=
  let w := packW gs
  (((1 + (packGaps w 40 gs).1) * (1 + (packGaps w 40 gs.reverse).1)) >>> (w*(gs.sum - D))) %
    (1 <<< (w*(D+1)))

/-- The pair count at distance `d ≤ D`, read from the window. -/
def pairCount (gs : List Nat) (D win d : Nat) : Nat :=
  (win >>> (packW gs * (D - d))) % (1 <<< packW gs)

theorem pairCount_eq (gs : List Nat) (D d : Nat) (pos : ∀ g ∈ gs, 0 < g) (hD : D ≤ gs.sum)
    (hd : d ≤ D) : pairCount gs D (pairWindow gs D) d = Cut.count (fromDiffs 0 gs) d := by
  let Y := fromDiffs 0 gs
  let W := gs.sum
  let w := packW gs
  let B := 2^w
  have hB : 0 < B := Nat.pow_pos (by decide)
  have sorted := fromDiffs_sorted 0 gs pos
  have nd : Y.Nodup := sorted.imp (fun h => Nat.ne_of_lt h)
  have le : ∀ y ∈ Y, y ≤ W := by intro y hy; have := fromDiffs_le 0 gs y hy; simpa using this
  have lenY : Y.length = gs.length + 1 := by
    have : ∀ x (δ : List Nat), (fromDiffs x δ).length = δ.length + 1 := by
      intro x δ; induction δ generalizing x with
      | nil => rfl
      | cons e δ ih => simp [fromDiffs, ih]
    exact this 0 gs
  -- the two packed numbers
  have PY : 1 + (packGaps w 40 gs).1 = (Y.map (fun x => B^x)).sum := by
    rw [packGaps_eq, ← pk_pow]
    change 1 + pk w (fromDiffs 0 gs).tail = pk w Y
    rw [show Y = 0 :: (fromDiffs 0 gs).tail from fromDiffs_head 0 gs]
    simp [pk]
  have PE : 1 + (packGaps w 40 gs.reverse).1 = ((Y.map (fun y => W - y)).map (fun x => B^x)).sum := by
    rw [packGaps_eq, ← pk_pow]
    have h0 : 1 + pk w (fromDiffs 0 gs.reverse).tail = pk w (fromDiffs 0 gs.reverse) := by
      rw [fromDiffs_head 0 gs.reverse]; simp [pk]
    rw [h0, fromDiffs_reverse, pk_reverse]
  -- the product is a packed histogram of the exponent sums
  let es := Y.flatMap (fun x => (Y.map (fun y => W - y)).map (x + ·))
  have prod : (1 + (packGaps w 40 gs).1) * (1 + (packGaps w 40 gs.reverse).1) = packCounts B es := by
    rw [PY, PE, sum_pow_mul, packCounts_sum]
  have space : ∀ j, es.count j < B := by
    intro j
    have c1 : es.count j ≤ Y.length := count_pairSums_le Y W j nd le
    have : gs.length + 1 < 2^(Nat.log2 (gs.length + 1) + 1) := Nat.lt_log2_self
    change es.count j < 2^(Nat.log2 (gs.length + 1) + 1)
    omega
  have digit := pack_digit B (W - d) es hB space
  have hdW : d ≤ W := by omega
  rw [count_pairSums Y W d nd le hdW] at digit
  -- reading the digit through the two shifts
  unfold pairCount pairWindow
  simp only
  rw [prod, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft,
    Nat.pow_mul, Nat.pow_mul, Nat.pow_mul]
  change packCounts B es / B^(W - D) % B^(D+1) / B^(D - d) % B = _
  rw [window_digit _ _ _ _ _ hB (by omega), show W - D + (D - d) = W - d by omega]
  exact digit

/-- The intermediate-height check: pair counts from one product, then the
`t ≥ 2` and `t = 1` budgets at every distance. -/
def smallCheck (even : Bool) (h : Nat) : Bool :=
  let gs := rowsOf even h
  let k := cutoff even h
  let D := slots k + 2*k
  let win := pairWindow gs D
  decide (D ≤ gs.sum) && decide (k ≤ 3*h) && (List.range (D - 3*h - 1)).all (fun i =>
    let d := 3*h + 1 + i
    let c := pairCount gs D win d
    decide (c + d / k + (if d % k = 0 then (k - 3) - d / k else 0) +
        2*(2*((d - k)/(k+1)) + 2) + min (k - 3) (d / k) + 1 < d) &&
      decide (c + 3*(2*((d-1)/(k+1)) + 2) + 1 < d))

end Golomb.AW
