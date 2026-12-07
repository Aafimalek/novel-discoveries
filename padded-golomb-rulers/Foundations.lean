import Std

namespace Golomb

/-- Counts matches of the selected bit in two aligned words. -/
def aligned (bit : Bool) : List Bool → List Bool → Nat
  | x::xs, y::ys => (if x = bit ∧ y = bit then 1 else 0) + aligned bit xs ys
  | _, _ => 0

def pairs (bit : Bool) (d : Nat) (w : List Bool) := aligned bit w (w.drop d)

/-- True entries are marks; exterior false entries never contribute mark pairs. -/
def Admissible (g : Nat) (w : List Bool) := ∀ d, 0 < d → pairs true d w ≤ g

private theorem balance (x y : List Bool) (e : x.length = y.length) :
    x.count true + y.count true + aligned false x y = aligned true x y + x.length := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [aligned]
  | cons a x ih =>
    cases y with
    | nil => simp at e
    | cons b y =>
      have h := ih y (by simpa using e)
      cases a <;> cases b <;> simp [aligned] <;> omega

private theorem trim (c : Bool) (x y : List Bool) :
    aligned c (x.take y.length) y = aligned c x y := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y => simp [aligned, ih]

/-- Adding an exterior hole on either side converts a cap on mark pairs into
a cap on hole pairs, with explicit dependence on the interval length. -/
theorem sentinelBalance (w : List Bool) (s : Nat) :
    pairs false (s+1) (false :: w ++ [false]) + 2*w.count true ≤
      pairs true (s+1) (false :: w ++ [false]) + w.length + s + 1 := by
  let v := false :: w ++ [false]
  by_cases hd : s+1 ≤ v.length
  · let m := v.length-(s+1)
    have hm : m ≤ w.length+1 := by dsimp [m,v]; simp
    have h₁ : (v.take (s+1)).count true ≤ s := by
      simp [v]
      exact Nat.le_trans (List.count_le_length ..) (by simp [Nat.min_le_left])
    have h₂ : (v.drop m).count true ≤ s := by
      have eqv : v = (false :: w) ++ [false] := rfl
      rw [eqv, List.drop_append_of_le_length (by simpa using hm)]
      simp only [List.count_append]; simp
      have := List.count_le_length (a := true) (l := (false :: w).drop m)
      simp [m, v] at * <;> omega
    have split₁ := congrArg (List.count true) (List.take_append_drop (s+1) v)
    have split₂ := congrArg (List.count true) (List.take_append_drop m v)
    simp only [List.count_append] at split₁ split₂
    have hl : (v.drop (s+1)).length = m := by simp [m]
    have ht : (v.take m).length = m := by simp [m]
    have bal := balance (v.take m) (v.drop (s+1)) (ht.trans hl.symm)
    have tr (c) : aligned c (v.take m) (v.drop (s+1)) = pairs c (s+1) v := by
      unfold pairs
      rw [← hl, trim]
    rw [tr false, tr true, ht] at bal
    have hv : v.count true = w.count true := by simp [v]
    change pairs false (s+1) v + 2*w.count true ≤ pairs true (s+1) v + w.length+s+1
    have he : m+(s+1)=w.length+2 := by dsimp [m,v] at *; simp_all; omega
    omega
  · have he : v.drop (s+1) = [] := List.drop_eq_nil_of_le (by omega)
    change aligned false v (v.drop (s+1)) + 2*w.count true ≤ aligned true v (v.drop (s+1)) + w.length+s+1
    rw [he]
    have hz (c) : aligned c v [] = 0 := by cases v <;> rfl
    rw [hz, hz]
    have := List.count_le_length (a := true) (l := w)
    simp [v] at hd
    omega

/-- Encoding a run of n marks followed by the next (possibly virtual) hole. -/
def tailWord : List Nat → List Bool
  | [] => []
  | n::ns => List.replicate n true ++ false :: tailWord ns

def guarded (ns : List Nat) := false :: tailWord ns

private theorem suffixPairs (bit a : Bool) (d : Nat) (xs : List Bool) :
    pairs bit d xs ≤ pairs bit d (a::xs) := by
  cases d with
  | zero => simp [pairs,aligned]
  | succ d =>
    simp only [pairs, List.drop_succ_cons]
    cases e : xs.drop d with
    | nil =>
      rw [List.drop_add_one_eq_tail_drop, e]; cases xs <;> simp [aligned]
    | cons y ys =>
      rw [List.drop_add_one_eq_tail_drop, e]; simp [aligned]

private theorem prefixPairs (bit : Bool) (d : Nat) (pre xs : List Bool) :
    pairs bit d xs ≤ pairs bit d (pre ++ xs) := by
  induction pre with
  | nil => exact Nat.le_refl _
  | cons a pre ih => exact Nat.le_trans ih (suffixPairs bit a d _)

/-- Every run of n marks gives a distinct pair of bounding holes at n+1. -/
theorem runs_le_pairs (ns : List Nat) (n : Nat) :
    ns.count n ≤ pairs false (n+1) (guarded ns) := by
  induction ns with
  | nil => simp
  | cons a ns ih =>
    have bound := prefixPairs false (n+1) (List.replicate a true) (guarded ns)
    change _ ≤ pairs false (n+1) (false :: (List.replicate a true ++ guarded ns))
    by_cases eq : a = n
    · subst a
      have h : pairs false (n+1) (false :: (List.replicate n true ++ guarded ns)) =
          1 + pairs false (n+1) (List.replicate n true ++ guarded ns) := by
        unfold pairs
        rw [List.drop_succ_cons, List.drop_add_one_eq_tail_drop]
        simp [guarded, aligned]
      rw [h]; simp; omega
    · have := suffixPairs false false (n+1) (List.replicate a true ++ guarded ns)
      simp [eq]; omega

private theorem endAlignedRight (x y : List Bool) :
    aligned true x (y ++ [false]) = aligned true x y := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => simp [aligned]
    | cons b y => simp [aligned, ih]

private theorem endAlignedLeft (x y : List Bool) :
    aligned true (x ++ [false]) y = aligned true x y := by
  induction x generalizing y with
  | nil => cases y <;> simp [aligned]
  | cons a x ih => cases y <;> simp [aligned, ih]

private theorem prependFalse (s : Nat) (w : List Bool) :
    pairs true (s+1) (false::w) = pairs true (s+1) w := by
  unfold pairs
  rw [List.drop_succ_cons, List.drop_add_one_eq_tail_drop]
  cases e : w.drop s <;> simp [aligned]

theorem sentinelMarks (w : List Bool) (s : Nat) :
    pairs true (s+1) (false :: w ++ [false]) = pairs true (s+1) w := by
  change pairs true (s+1) (false :: (w ++ [false])) = _
  rw [prependFalse]
  unfold pairs
  by_cases hd : s+1 ≤ w.length
  · rw [List.drop_append_of_le_length hd, endAlignedRight, endAlignedLeft]
  · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by omega)]
    rw [endAlignedLeft]

def runs (n : Nat) : List Bool → List Nat
  | [] => [n]
  | false::w => n :: runs 0 w
  | true::w => runs (n+1) w

private theorem encodeRuns (n : Nat) (w : List Bool) :
    tailWord (runs n w) = List.replicate n true ++ (w ++ [false]) := by
  induction w generalizing n with
  | nil => simp [runs, tailWord]
  | cons a w ih =>
    cases a <;> simp [runs, tailWord, ih, List.replicate_succ', List.append_assoc]

private theorem runSizes (n : Nat) (w : List Bool) :
    (runs n w).length + w.count true = w.length+1 ∧
      (runs n w).sum = n+w.count true := by
  induction w generalizing n with
  | nil => simp [runs]
  | cons a w ih =>
    cases a
    · specialize ih 0; simp [runs] at *; omega
    · specialize ih (n+1); simp [runs] at *; omega

/-- slots q is the number of available run lengths strictly below q,
and weight q is their total length. A run of length i has capacity i. -/
def slots : Nat → Nat
  | 0 => 0
  | q+1 => slots q + q

def weight : Nat → Nat
  | 0 => 0
  | q+1 => weight q + q*q

private def below (q : Nat) (xs : List Nat) := xs.countP (· < q)
private def deficit (q : Nat) (xs : List Nat) := (xs.map (q - ·)).sum

private theorem below_step (q : Nat) (xs : List Nat) :
    below (q+1) xs = below q xs + xs.count q := by
  induction xs with
  | nil => simp [below]
  | cons a xs ih =>
    simp only [below, List.countP_cons, List.count_cons] at *
    by_cases h : a < q <;> by_cases e : a=q <;> simp [h,e,show (a<q+1) ↔ a<q ∨ a=q by omega] <;> omega

private theorem deficit_step (q : Nat) (xs : List Nat) :
    deficit (q+1) xs = deficit q xs + below (q+1) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [deficit, below, List.map_cons, List.sum_cons, List.countP_cons] at *
    by_cases h : a < q+1 <;> simp [h] <;> omega

private theorem dual (xs : List Nat) (caps : ∀ i, xs.count i ≤ i) (q : Nat) :
    below q xs ≤ slots q ∧ deficit q xs + weight q ≤ q * slots q := by
  induction q with
  | zero =>
    have zeroSum : (xs.map (fun _ => (0:Nat))).sum = 0 := by
      clear caps
      induction xs with
      | nil => rfl
      | cons a xs ih => simp_all
    simp [below, deficit, slots, weight, zeroSum]
  | succ q ih =>
    have hb := below_step q xs
    have hd := deficit_step q xs
    have hc := caps q
    simp only [slots, weight, Nat.succ_mul, Nat.mul_add]
    omega

private theorem boundDeficit (xs : List Nat) (q : Nat) :
    q*xs.length ≤ xs.sum + deficit q xs := by
  induction xs with
  | nil => simp [deficit]
  | cons a xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.sum_cons, deficit, List.map_cons] at *
    omega

theorem cheapestRuns (xs : List Nat) (caps : ∀ i, xs.count i ≤ i)
    (q t : Nat) (len : xs.length = slots q + t) :
    weight q + q*t ≤ xs.sum := by
  have hl := boundDeficit xs q
  have hb := (dual xs caps q).2
  rw [len, Nat.mul_add] at hl
  omega

/-- Literal interval words: each true position is a mark. Length is diameter plus one
when both endpoints are marked. Lower bounds also hold with empty endpoints. -/
theorem unitLower (w : List Bool) (g b : Nat) (ad : Admissible g w)
    (size : w.count true = g+b) : g+2*b ≤ w.length+1 := by
  have h := sentinelBalance w 0
  rw [sentinelMarks, size] at h
  have := ad (0+1) (by decide)
  omega

/-- At the unit-edge diameter every run capacity follows from actual pairs. -/
theorem thresholdLower (w : List Bool) (g b q t : Nat) (ad : Admissible g w)
    (size : w.count true = g+b) (tight : w.length+1=g+2*b)
    (cut : b = slots q + t) : weight q + q*t ≤ g+b := by
  let xs := runs 0 w
  have he : guarded xs = false :: w ++ [false] := by simp [guarded,xs,encodeRuns]
  have cs := runSizes 0 w
  have len : xs.length = slots q + t := by dsimp [xs]; omega
  have caps (i : Nat) : xs.count i ≤ i := by
    have hp := runs_le_pairs xs i
    rw [he] at hp
    have h := sentinelBalance w i
    rw [sentinelMarks, size] at h
    have := ad (i+1) (by omega)
    omega
  have h := cheapestRuns xs caps q t len
  dsimp [xs] at h
  omega

/-- For the cap one below the formula, the *same* diameter remains a lower bound. -/
theorem oneBelowLower (w : List Bool) (g b q t : Nat) (ad : Admissible g w)
    (size : w.count true = g+b) (oneBelow : weight q + q*t = g+b+1)
    (cut : b = slots q+t) : g+2*b+1 ≤ w.length+1 := by
  have hu := unitLower w g b ad size
  by_cases e : w.length+1 = g+2*b
  · have h := thresholdLower w g b q t ad size e cut
    omega
  · omega

theorem cutExists (b : Nat) (hb : 0 < b) :
    ∃ q t, b = slots q+t ∧ 0<t ∧ t≤q := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases z : b=0
    · subst b; exact ⟨1,1,by decide,by decide,by decide⟩
    · obtain ⟨q,t,he,ht,hq⟩ := ih (by omega)
      by_cases last : t=q
      · exact ⟨q+1,1,by simp [slots]; omega,by decide,by omega⟩
      · exact ⟨q,t+1,by omega,by omega,by omega⟩

#print axioms thresholdLower
#print axioms oneBelowLower
#print axioms cutExists

private theorem bitCounts (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp <;> omega

/-- The paper's padded burden, defined on a literal word. Boundary terms
count the holes in the d leftmost and d rightmost positions separately. -/
def burden (w : List Bool) (d : Nat) :=
  pairs false d w + (w.take d).count false + (w.drop (w.length-d)).count false

theorem complementIdentity (w : List Bool) (d : Nat) :
    pairs true d w + 2*w.count false = w.length-d + burden w d := by
  let n := w.length-d
  have hn : n ≤ w.length := Nat.sub_le ..
  have l : (w.take n).length=n := by simp [hn]
  have r : (w.drop d).length=n := by simp [n]
  have bn := balance (w.take n) (w.drop d) (l.trans r.symm)
  have tr (c) : aligned c (w.take n) (w.drop d)=pairs c d w := by
    unfold pairs
    rw [← r,trim]
  rw [tr false,tr true,l] at bn
  have leftC := bitCounts (w.take n)
  have rightC := bitCounts (w.drop d)
  rw [l] at leftC
  rw [r] at rightC
  have h₁ := congrArg (List.count false) (List.take_append_drop n w)
  have h₂ := congrArg (List.count false) (List.take_append_drop d w)
  simp only [List.count_append] at h₁ h₂
  change _ = n + (pairs false d w + _ + (w.drop n).count false)
  omega

theorem atThresholdIdentity (w : List Bool) (g b d : Nat) (hd : d≤w.length)
    (sz : w.count true = g+b) (width : w.length+1=g+2*b) :
    pairs true d w + d = g+1+burden w d := by
  have := complementIdentity w d
  have := bitCounts w
  omega

theorem widthAboveCap (w : List Bool) (d : Nat) : pairs true d w ≤ w.length-d := by
  have bound (x y : List Bool) : aligned true x y ≤ y.length := by
    induction x generalizing y with
    | nil => cases y <;> simp [aligned]
    | cons a x ih =>
      cases y with
      | nil => exact Nat.le_refl _
      | cons b y =>
        specialize ih y
        cases a <;> cases b <;> simp [aligned] <;> omega
  simpa [pairs] using bound w (w.drop d)

theorem slackOfBurden (w : List Bool) (g b D : Nat)
    (sz : w.count true=g+1+b) (width : w.length+1=g+1+2*b)
    (short : ∀ d, 0<d → d≤D → d≤2*b → burden w d<d)
    (medium : ∀ d, D<d → d≤2*b → burden w d+1<d) :
    Admissible (g+1) w ∧ ∀ d, D<d → pairs true d w≤g := by
  have both (d : Nat) (pos : 0<d) :
      pairs true d w≤g+1 ∧ (D<d → pairs true d w≤g) := by
    have crude := widthAboveCap w d
    by_cases inside : d≤w.length ∧ d≤2*b
    · have identity := atThresholdIdentity w (g+1) b d inside.1 sz width
      by_cases early : d≤D
      · have := short d pos early inside.2
        omega
      · have := medium d (by omega) inside.2
        omega
    · omega
  exact ⟨fun d hd => (both d hd).1,fun d hd => (both d (by omega)).2 hd⟩

theorem weightFormula (q : Nat) :
    3*(weight q : Int)-3*(slots q : Int)=(q:Int)*(q-1 : Int)*(q-2 : Int) := by
  induction q with
  | zero => decide
  | succ q ih =>
    simp [weight, slots, Int.natCast_succ, Int.natCast_add, Int.natCast_mul]
    grind

#print axioms complementIdentity
#print axioms slackOfBurden
#print axioms weightFormula

end Golomb
