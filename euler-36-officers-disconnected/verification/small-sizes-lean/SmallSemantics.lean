import SmallRelabel
import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Algebra.BigOperators.Fin

/-!
# Canonical semantics of the size-14/15/16 CNF variables

Every propositional variable (Lean index = DIMACS index − 1) has a fixed meaning
in terms of a design `D`:

* `v < 1296`: the word with base-6 digits of `v` belongs to `D`;
* `1296 ≤ v < 1512`: with `q = v - 1296`, the pair `(pI (q/36), q/6 % 6)`,
  `(pJ (q/36), q % 6)` is used;
* `1512 ≤ v < 1656`: with `q = v - 1512`, the label `(q/36, q/6 % 6)` has
  frequency at least `q % 6 + 1`;
* `1656 ≤ v`: with `q = v - 1656`, at least `q % 18 + 1` of the first
  `q % 648 / 18 + 1` threshold variables of coordinate `q / 648` are true
  (threshold `t` of a coordinate being "label `t / 6` has frequency `≥ t % 6 + 1`").
-/

namespace LatinGap.Small

open Finset

/-! ## Layout -/

/-- A natural number reduced to a value. -/
def f6 (x : ℕ) : Fin 6 := ⟨x % 6, Nat.mod_lt _ (by decide)⟩

/-- A natural number reduced to a coordinate. -/
def f4 (x : ℕ) : Coord := ⟨x % 4, Nat.mod_lt _ (by decide)⟩

/-- First coordinate of pair number `p`: `(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)`. -/
def pI (p : ℕ) : ℕ := if p < 3 then 0 else if p < 5 then 1 else 2

/-- Second coordinate of pair number `p`. -/
def pJ (p : ℕ) : ℕ :=
  if p = 0 then 1 else if p = 1 then 2 else if p = 2 then 3 else if p = 3 then 2 else 3

/-- Base-6 digit of a word index in coordinate `i`. -/
def dg (v i : ℕ) : ℕ :=
  if i = 0 then v / 216 % 6 else if i = 1 then v / 36 % 6 else if i = 2 then v / 6 % 6
  else v % 6

/-- The word with the digits of `v`. -/
def wordOf (v : ℕ) : Word 6 := fun i => f6 (dg v i)

/-- Index of a word variable. -/
def wIdx (u : Word 6) : ℕ := 216 * (u 0 : ℕ) + 36 * (u 1 : ℕ) + 6 * (u 2 : ℕ) + (u 3 : ℕ)

/-- Index of the pair variable of pair number `p` with values `a`, `b`. -/
def pIdx (p a b : ℕ) : ℕ := 1296 + 36 * p + 6 * a + b

/-- Index of the threshold variable "label `(g,a)` has frequency at least `d`". -/
def tIdx (g a d : ℕ) : ℕ := 1512 + 36 * g + 6 * a + (d - 1)

/-- Index of the counter variable `S(g,k,j)`. -/
def sIdx (g k j : ℕ) : ℕ := 1656 + 648 * g + 18 * (k - 1) + (j - 1)

/-- Number of true threshold inputs among the first `k` of coordinate `g`. -/
noncomputable def cnt (D : Design 6) (g : Coord) (k : ℕ) : ℕ :=
  ((range k).filter fun t => t % 6 + 1 ≤ freq D (g, f6 (t / 6))).card

/-- The canonical valuation of a design. -/
def val (D : Design 6) : Sat.Valuation := fun v =>
  if v < 1296 then wordOf v ∈ D
  else if v < 1512 then
    Used D (f4 (pI ((v - 1296) / 36)), f6 ((v - 1296) / 6))
      (f4 (pJ ((v - 1296) / 36)), f6 (v - 1296))
  else if v < 1656 then
    (v - 1512) % 6 + 1 ≤ freq D (f4 ((v - 1512) / 36), f6 ((v - 1512) / 6))
  else (v - 1656) % 18 + 1 ≤ cnt D (f4 ((v - 1656) / 648)) ((v - 1656) % 648 / 18 + 1)

variable {D : Design 6}

private theorem ite_t {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

private theorem ite_f {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem val_word (v : ℕ) (hv : v < 1296) : val D v ↔ wordOf v ∈ D := by
  unfold val; rw [ite_t hv]

theorem val_pair (p a b : ℕ) (hp : p < 6) (ha : a < 6) (hb : b < 6) :
    val D (pIdx p a b) ↔ Used D (f4 (pI p), f6 a) (f4 (pJ p), f6 b) := by
  unfold val pIdx
  rw [ite_f (by omega), ite_t (by omega)]
  have h1 : (1296 + 36 * p + 6 * a + b - 1296) / 36 = p := by omega
  have h2 : f6 ((1296 + 36 * p + 6 * a + b - 1296) / 6) = f6 a := by
    unfold f6; ext; simp only; omega
  have h3 : f6 (1296 + 36 * p + 6 * a + b - 1296) = f6 b := by
    unfold f6; ext; simp only; omega
  rw [h1, h2, h3]

theorem val_thr (g a d : ℕ) (hg : g < 4) (ha : a < 6) (hd1 : 1 ≤ d) (hd : d ≤ 6) :
    val D (tIdx g a d) ↔ d ≤ freq D (f4 g, f6 a) := by
  unfold val tIdx
  rw [ite_f (by omega), ite_f (by omega), ite_t (by omega)]
  have h0 : (1512 + 36 * g + 6 * a + (d - 1) - 1512) % 6 + 1 = d := by omega
  have h1 : f4 ((1512 + 36 * g + 6 * a + (d - 1) - 1512) / 36) = f4 g := by
    unfold f4; ext; simp only; omega
  have h2 : f6 ((1512 + 36 * g + 6 * a + (d - 1) - 1512) / 6) = f6 a := by
    unfold f6; ext; simp only; omega
  rw [h0, h1, h2]

theorem val_cnt (g k j : ℕ) (hg : g < 4) (hk1 : 1 ≤ k) (hk : k ≤ 36) (hj1 : 1 ≤ j)
    (hj : j ≤ 18) : val D (sIdx g k j) ↔ j ≤ cnt D (f4 g) k := by
  unfold val sIdx
  rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
  have h0 : (1656 + 648 * g + 18 * (k - 1) + (j - 1) - 1656) % 18 + 1 = j := by omega
  have h1 : f4 ((1656 + 648 * g + 18 * (k - 1) + (j - 1) - 1656) / 648) = f4 g := by
    unfold f4; ext; simp only; omega
  have h2 : (1656 + 648 * g + 18 * (k - 1) + (j - 1) - 1656) % 648 / 18 + 1 = k := by
    omega
  rw [h0, h1, h2]

theorem f6_val (a : Fin 6) : f6 (a : ℕ) = a := by
  unfold f6; ext; simp only; omega

theorem f4_val (g : Coord) : f4 (g : ℕ) = g := by
  unfold f4; ext; simp only; omega

theorem wordOf_wIdx (u : Word 6) : wordOf (wIdx u) = u := by
  funext i
  have h0 := (u 0).2; have h1 := (u 1).2; have h2 := (u 2).2; have h3 := (u 3).2
  fin_cases i <;> (unfold wordOf dg wIdx f6; ext; simp; omega)

theorem wIdx_lt (u : Word 6) : wIdx u < 1296 := by
  have h0 := (u 0).2; have h1 := (u 1).2; have h2 := (u 2).2; have h3 := (u 3).2
  unfold wIdx; omega

theorem wIdx_wordOf (v : ℕ) (hv : v < 1296) : wIdx (wordOf v) = v := by
  unfold wIdx wordOf dg f6; simp; omega

/-! ## Literals -/

/-- A literal is true under a valuation. -/
def LitTrue (v : Sat.Valuation) : Sat.Literal → Prop
  | .pos i => v i
  | .neg i => ¬ v i

theorem satisfies_of_mem {v : Sat.Valuation} {c : List Sat.Literal} {l : Sat.Literal}
    (hl : l ∈ c) (h : LitTrue v l) : v.satisfies c := by
  induction c with
  | nil => simp at hl
  | cons l' c ih =>
    show v.neg l' → v.satisfies c
    intro hn
    rcases List.mem_cons.mp hl with rfl | hl
    · cases l <;> simp_all [LitTrue, Sat.Valuation.neg]
    · exact ih hl

theorem lit_pos {v : Sat.Valuation} {c : List Sat.Literal} {i : ℕ} (hl : Sat.Literal.pos i ∈ c)
    (h : v i) : v.satisfies c := satisfies_of_mem hl h

theorem lit_neg {v : Sat.Valuation} {c : List Sat.Literal} {i : ℕ} (hl : Sat.Literal.neg i ∈ c)
    (h : ¬ v i) : v.satisfies c := satisfies_of_mem hl h

/-! ## Small arithmetic facts about the layout -/

theorem f4_val_lt (i : ℕ) (hi : i < 4) : (f4 i : ℕ) = i := by
  unfold f4; simp only; omega

theorem f6_val_lt (a : ℕ) (ha : a < 6) : (f6 a : ℕ) = a := by
  unfold f6; simp only; omega

theorem f4_ne {i j : ℕ} (hi : i < 4) (hj : j < 4) (h : i ≠ j) : f4 i ≠ f4 j := by
  intro e; apply h
  have := congrArg Fin.val e
  rwa [f4_val_lt i hi, f4_val_lt j hj] at this

theorem dg_lt (v i : ℕ) : dg v i < 6 := by
  unfold dg; split_ifs <;> omega

theorem wordOf_f4 (v i : ℕ) (hi : i < 4) : wordOf v (f4 i) = f6 (dg v i) := by
  unfold wordOf; rw [f4_val_lt i hi]

theorem pI_lt (p : ℕ) : pI p < 4 := by unfold pI; split_ifs <;> omega
theorem pJ_lt (p : ℕ) : pJ p < 4 := by unfold pJ; split_ifs <;> omega
theorem pI_lt_pJ (p : ℕ) (hp : p < 6) : pI p < pJ p := by
  unfold pI pJ; split_ifs <;> omega

/-- Pair number of two coordinates `i < j`. -/
def pnum (i j : ℕ) : ℕ := if i = 0 then j - 1 else if i = 1 then j + 1 else 5

theorem pnum_lt (i j : ℕ) (hij : i < j) (hj : j < 4) : pnum i j < 6 := by
  unfold pnum; split_ifs <;> omega
theorem pI_pnum (i j : ℕ) (hij : i < j) (hj : j < 4) : pI (pnum i j) = i := by
  interval_cases j <;> interval_cases i <;> rfl
theorem pJ_pnum (i j : ℕ) (hij : i < j) (hj : j < 4) : pJ (pnum i j) = j := by
  interval_cases j <;> interval_cases i <;> rfl
theorem pnum_pI (p : ℕ) (hp : p < 6) : pnum (pI p) (pJ p) = p := by
  interval_cases p <;> rfl

/-- The variable of the pair `(i,a)`, `(j,b)` of distinct coordinates. -/
def pv (i j a b : ℕ) : ℕ := if i < j then pIdx (pnum i j) a b else pIdx (pnum j i) b a

theorem val_pv (i j a b : ℕ) (hi : i < 4) (hj : j < 4) (hij : i ≠ j) (ha : a < 6)
    (hb : b < 6) : val D (pv i j a b) ↔ Used D (f4 i, f6 a) (f4 j, f6 b) := by
  unfold pv
  split_ifs with h
  · rw [val_pair _ _ _ (pnum_lt i j h hj) ha hb, pI_pnum i j h hj, pJ_pnum i j h hj]
  · have h' : j < i := by omega
    rw [val_pair _ _ _ (pnum_lt j i h' hi) hb ha, pI_pnum j i h' hi, pJ_pnum j i h' hi]
    exact ⟨used_symm, used_symm⟩

/-! ## Clause comparison -/

/-- Boolean equality of literals. -/
def litEqb : Sat.Literal → Sat.Literal → Bool
  | .pos a, .pos b => a == b
  | .neg a, .neg b => a == b
  | _, _ => false

/-- Boolean equality of clauses. -/
def clEqb : List Sat.Literal → List Sat.Literal → Bool
  | [], [] => true
  | a :: as, b :: bs => litEqb a b && clEqb as bs
  | _, _ => false

theorem litEqb_eq {a b : Sat.Literal} (h : litEqb a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [litEqb]

theorem clEqb_eq {a b : List Sat.Literal} (h : clEqb a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [clEqb]
  | cons x xs ih =>
    cases b with
    | nil => simp [clEqb] at h
    | cons y ys =>
      simp only [clEqb, Bool.and_eq_true] at h
      rw [litEqb_eq h.1, ih h.2]

/-- The word index with the four given digits. -/
def wFrom (x0 x1 x2 x3 : ℕ) : ℕ := 216 * x0 + 36 * x1 + 6 * x2 + x3

/-! ## Hypotheses -/

/-- What the link needs from a design. -/
structure Hyp (D : Design 6) (N m : ℕ) : Prop where
  linear : Linear D
  saturated : Saturated D
  card : D.card = N
  normal : Normal D m

/-! ## Family 1: a selected word uses each of its pairs -/

/-- `[¬W, P]` for word `W` and pair number `p`. -/
def genWP (w p : ℕ) : List Sat.Literal :=
  [.neg w, .pos (pIdx p (dg w (pI p)) (dg w (pJ p)))]

def chkWP : List Sat.Literal → Bool
  | [.neg w, .pos q] => decide (w < 1296) && decide (1296 ≤ q) && decide (q < 1512) &&
      clEqb [.neg w, .pos q] (genWP w ((q - 1296) / 36))
  | _ => false

theorem genWP_sound (w p : ℕ) (hw : w < 1296) (hp : p < 6) :
    (val D).satisfies (genWP w p) := by
  by_cases hin : val D w
  · apply lit_pos (i := pIdx p (dg w (pI p)) (dg w (pJ p))) (by simp [genWP])
    rw [val_pair _ _ _ hp (dg_lt _ _) (dg_lt _ _)]
    rw [val_word w hw] at hin
    refine ⟨f4_ne (pI_lt p) (pJ_lt p) (ne_of_lt (pI_lt_pJ p hp)), _, hin, ?_, ?_⟩
    · exact wordOf_f4 w _ (pI_lt p)
    · exact wordOf_f4 w _ (pJ_lt p)
  · exact lit_neg (by simp [genWP]) hin

theorem chkWP_sound {c : List Sat.Literal} (h : chkWP c = true) : (val D).satisfies c := by
  unfold chkWP at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hw, hq1⟩, hq2⟩, he⟩ := h
    rw [clEqb_eq he]
    exact genWP_sound _ _ hw (by omega)
  · simp at h

/-! ## Family 2: a used pair has a supporting word -/

/-- The word with values `a, b` on pair number `p` and `c, d` on the other two coordinates. -/
def supW (p a b c d : ℕ) : ℕ :=
  if p = 0 then wFrom a b c d else if p = 1 then wFrom a c b d
  else if p = 2 then wFrom a c d b else if p = 3 then wFrom c a b d
  else if p = 4 then wFrom c a d b else wFrom c d a b

/-- `[¬P, W₁, …, W₃₆]`. -/
def genSup (p a b : ℕ) : List Sat.Literal :=
  .neg (pIdx p a b) :: (List.range 36).map fun t => .pos (supW p a b (t / 6) (t % 6))

def chkSup : List Sat.Literal → Bool
  | .neg q :: rest => decide (1296 ≤ q) && decide (q < 1512) &&
      clEqb (.neg q :: rest) (genSup ((q - 1296) / 36) ((q - 1296) / 6 % 6) ((q - 1296) % 6))
  | _ => false

theorem genSup_sound (p a b : ℕ) (hp : p < 6) (ha : a < 6) (hb : b < 6) :
    (val D).satisfies (genSup p a b) := by
  by_cases hu : val D (pIdx p a b)
  · rw [val_pair _ _ _ hp ha hb] at hu
    obtain ⟨_, w, hw, hwi, hwj⟩ := hu
    have h0 := (w 0).2; have h1 := (w 1).2; have h2 := (w 2).2; have h3 := (w 3).2
    have hvi := congrArg Fin.val hwi
    have hvj := congrArg Fin.val hwj
    simp only at hvi hvj
    rw [f6_val_lt a ha] at hvi
    rw [f6_val_lt b hb] at hvj
    have key : ∃ c d, c < 6 ∧ d < 6 ∧ supW p a b c d = wIdx w := by
      interval_cases p <;> simp [pI, pJ, f4] at hvi hvj
      · exact ⟨w 2, w 3, h2, h3, by simp [supW, wFrom, wIdx]; omega⟩
      · exact ⟨w 1, w 3, h1, h3, by simp [supW, wFrom, wIdx]; omega⟩
      · exact ⟨w 1, w 2, h1, h2, by simp [supW, wFrom, wIdx]; omega⟩
      · exact ⟨w 0, w 3, h0, h3, by simp [supW, wFrom, wIdx]; omega⟩
      · exact ⟨w 0, w 2, h0, h2, by simp [supW, wFrom, wIdx]; omega⟩
      · exact ⟨w 0, w 1, h0, h1, by simp [supW, wFrom, wIdx]; omega⟩
    obtain ⟨c, d, hc, hd, he⟩ := key
    apply lit_pos (i := supW p a b c d)
    · apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨6 * c + d, List.mem_range.mpr (by omega), ?_⟩
      have e1 : (6 * c + d) / 6 = c := by omega
      have e2 : (6 * c + d) % 6 = d := by omega
      rw [e1, e2]
    · rw [he, val_word _ (wIdx_lt w), wordOf_wIdx]; exact hw
  · exact lit_neg (by simp [genSup]) hu

theorem chkSup_sound {c : List Sat.Literal} (h : chkSup c = true) : (val D).satisfies c := by
  unfold chkSup at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hq1, hq2⟩, he⟩ := h
    rw [clEqb_eq he]
    exact genSup_sound _ _ _ (by omega) (by omega) (by omega)
  · simp at h

/-! ## Family 3: linearity -/

/-- Two word indices agree in two distinct coordinates. -/
def agree2 (u v : ℕ) : Bool :=
  (List.range 4).any fun i => (List.range 4).any fun j =>
    decide (i ≠ j) && decide (dg u i = dg v i) && decide (dg u j = dg v j)

def chkColl : List Sat.Literal → Bool
  | [.neg u, .neg v] => decide (u < 1296) && decide (v < 1296) && decide (u ≠ v) && agree2 u v
  | _ => false

theorem chkColl_sound (hL : Linear D) {c : List Sat.Literal} (h : chkColl c = true) :
    (val D).satisfies c := by
  unfold chkColl at h
  split at h
  · rename_i u v
    simp only [agree2, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_range] at h
    obtain ⟨⟨⟨hu, hv⟩, hne⟩, i, hi, j, hj, ⟨hij, hei⟩, hej⟩ := h
    by_cases hU : val D u
    · apply lit_neg (i := v) (by simp)
      intro hV
      rw [val_word u hu] at hU
      rw [val_word v hv] at hV
      have heq := hL hU hV (i := f4 i) (j := f4 j) (f4_ne hi hj hij)
        (by rw [wordOf_f4 u i hi, wordOf_f4 v i hi, hei])
        (by rw [wordOf_f4 u j hj, wordOf_f4 v j hj, hej])
      apply hne
      rw [← wIdx_wordOf u hu, ← wIdx_wordOf v hv, heq]
    · exact lit_neg (by simp) hU
  · simp at h

/-! ## Family 4: saturation -/

/-- The six pair literals of the word index `w`. -/
def genCand (w : ℕ) : List Sat.Literal :=
  [.pos (pv 0 1 (dg w 0) (dg w 1)), .pos (pv 0 2 (dg w 0) (dg w 2)),
   .pos (pv 0 3 (dg w 0) (dg w 3)), .pos (pv 1 2 (dg w 1) (dg w 2)),
   .pos (pv 1 3 (dg w 1) (dg w 3)), .pos (pv 2 3 (dg w 2) (dg w 3))]

def chkCand : List Sat.Literal → Bool
  | [.pos q0, .pos q1, .pos q2, l3, l4, l5] =>
      clEqb [.pos q0, .pos q1, .pos q2, l3, l4, l5]
        (genCand (wFrom ((q0 - 1296) / 6 % 6) ((q0 - 1296) % 6) ((q1 - 1296) % 6)
          ((q2 - 1296) % 6)))
  | _ => false

theorem genCand_sound (hS : Saturated D) (w : ℕ) : (val D).satisfies (genCand w) := by
  obtain ⟨i, j, hu⟩ := hS (wordOf w)
  have hij : i ≠ j := hu.1
  have main : ∀ i j : ℕ, i < j → j < 4 →
      Used D (f4 i, wordOf w (f4 i)) (f4 j, wordOf w (f4 j)) →
      (val D).satisfies (genCand w) := by
    intro i j hij hj hU
    rw [wordOf_f4 w i (by omega), wordOf_f4 w j hj] at hU
    have hv : val D (pv i j (dg w i) (dg w j)) :=
      (val_pv i j _ _ (by omega) hj (by omega) (dg_lt _ _) (dg_lt _ _)).mpr hU
    refine lit_pos ?_ hv
    interval_cases j <;> interval_cases i <;> simp [genCand]
  have hi := i.2; have hj := j.2
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
  · apply main i j h hj
    rw [f4_val i, f4_val j]; exact hu
  · apply main j i h hi
    rw [f4_val i, f4_val j]
    exact used_symm hu

theorem chkCand_sound (hS : Saturated D) {c : List Sat.Literal} (h : chkCand c = true) :
    (val D).satisfies c := by
  unfold chkCand at h
  split at h
  · rw [clEqb_eq h]; exact genCand_sound hS _
  · simp at h

/-! ## Family 5: frequency thresholds by truth table -/

/-- The reference partner coordinate of a label in coordinate `g`. -/
def partner (g : ℕ) : ℕ := if g = 0 then 1 else 0

/-- Number of set bits among the low six bits. -/
def pc6 (x : ℕ) : ℕ :=
  (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 1 else 0) +
  (if x.testBit 2 then 1 else 0) + (if x.testBit 3 then 1 else 0) +
  (if x.testBit 4 then 1 else 0) + (if x.testBit 5 then 1 else 0)

/-- The literal of neighbour `b` in the threshold truth table. -/
def blockLit (g a b : ℕ) (bit : Bool) : Sat.Literal :=
  if bit then .neg (pv g (partner g) a b) else .pos (pv g (partner g) a b)

/-- One truth-table row: the six neighbour literals and the threshold literal. -/
def genThr (g a d mask : ℕ) : List Sat.Literal :=
  [blockLit g a 0 (mask.testBit 0), blockLit g a 1 (mask.testBit 1),
   blockLit g a 2 (mask.testBit 2), blockLit g a 3 (mask.testBit 3),
   blockLit g a 4 (mask.testBit 4), blockLit g a 5 (mask.testBit 5),
   if d ≤ pc6 mask then .pos (tIdx g a d) else .neg (tIdx g a d)]

/-- Whether a literal is negative. -/
def isNeg : Sat.Literal → Bool
  | .neg _ => true
  | .pos _ => false

/-- The mask read from the signs of six literals. -/
def maskOf (l0 l1 l2 l3 l4 l5 : Sat.Literal) : ℕ :=
  (if isNeg l0 then 1 else 0) + (if isNeg l1 then 2 else 0) + (if isNeg l2 then 4 else 0) +
  (if isNeg l3 then 8 else 0) + (if isNeg l4 then 16 else 0) + (if isNeg l5 then 32 else 0)

/-- The variable of a literal. -/
def litVar : Sat.Literal → ℕ
  | .pos a => a
  | .neg a => a

def chkThr : List Sat.Literal → Bool
  | [l0, l1, l2, l3, l4, l5, l6] =>
      let t := litVar l6 - 1512
      decide (1512 ≤ litVar l6) && decide (litVar l6 < 1656) &&
        clEqb [l0, l1, l2, l3, l4, l5, l6]
          (genThr (t / 36) (t / 6 % 6) (t % 6 + 1) (maskOf l0 l1 l2 l3 l4 l5))
  | _ => false

theorem partner_lt (g : ℕ) : partner g < 4 := by unfold partner; split_ifs <;> omega
theorem partner_ne (g : ℕ) : g ≠ partner g := by unfold partner; split_ifs <;> omega

theorem genThr_sound (hL : Linear D) (g a d mask : ℕ) (hg : g < 4) (ha : a < 6)
    (hd1 : 1 ≤ d) (hd : d ≤ 6) : (val D).satisfies (genThr g a d mask) := by
  classical
  have hpv (b : ℕ) (hb : b < 6) : val D (pv g (partner g) a b) ↔
      Used D (f4 g, f6 a) (f4 (partner g), f6 b) :=
    val_pv _ _ _ _ hg (partner_lt g) (partner_ne g) ha hb
  -- if some neighbour literal is true we are done
  by_cases hall : ∀ b < 6, (Used D (f4 g, f6 a) (f4 (partner g), f6 b) ↔ mask.testBit b)
  · have hfreq : freq D (f4 g, f6 a) = pc6 mask := by
      have hne : (f4 g, f6 a).1 ≠ f4 (partner g) := f4_ne hg (partner_lt g) (partner_ne g)
      have hN : neighbors D (f4 g, f6 a) (f4 (partner g)) =
          univ.filter (fun b => Used D (f4 g, f6 a) (f4 (partner g), b)) := by
        ext b; simp [mem_neighbors hne]
      rw [← card_neighbors hL hne, hN, card_filter, Fin.sum_univ_six]
      have h0 : Used D (f4 g, f6 a) (f4 (partner g), 0) ↔ mask.testBit 0 = true :=
        hall 0 (by norm_num)
      have h1 : Used D (f4 g, f6 a) (f4 (partner g), 1) ↔ mask.testBit 1 = true :=
        hall 1 (by norm_num)
      have h2 : Used D (f4 g, f6 a) (f4 (partner g), 2) ↔ mask.testBit 2 = true :=
        hall 2 (by norm_num)
      have h3 : Used D (f4 g, f6 a) (f4 (partner g), 3) ↔ mask.testBit 3 = true :=
        hall 3 (by norm_num)
      have h4 : Used D (f4 g, f6 a) (f4 (partner g), 4) ↔ mask.testBit 4 = true :=
        hall 4 (by norm_num)
      have h5 : Used D (f4 g, f6 a) (f4 (partner g), 5) ↔ mask.testBit 5 = true :=
        hall 5 (by norm_num)
      simp only [h0, h1, h2, h3, h4, h5, pc6]
    have hT := val_thr (D := D) g a d hg ha hd1 hd
    by_cases hdc : d ≤ pc6 mask
    · apply lit_pos (i := tIdx g a d) (by simp [genThr, hdc])
      exact hT.mpr (hfreq ▸ hdc)
    · apply lit_neg (i := tIdx g a d) (by simp [genThr, hdc])
      intro h; exact hdc (hfreq ▸ hT.mp h)
  · push Not at hall
    obtain ⟨b, hb, hmis⟩ := hall
    have hmem : blockLit g a b (mask.testBit b) ∈ genThr g a d mask := by
      interval_cases b <;> simp [genThr]
    refine satisfies_of_mem hmem ?_
    unfold blockLit LitTrue
    cases hbit : mask.testBit b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hpv b hb]
      rw [hbit] at hmis
      tauto
    · simp only [↓reduceIte]
      rw [hpv b hb]
      rw [hbit] at hmis
      tauto

theorem chkThr_sound (hL : Linear D) {c : List Sat.Literal} (h : chkThr c = true) :
    (val D).satisfies c := by
  unfold chkThr at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, he⟩ := h
    rw [clEqb_eq he]
    exact genThr_sound hL _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  · simp at h

/-! ## Family 6: unit clauses of the normalization -/

def chkUnit (m : ℕ) : List Sat.Literal → Bool
  | [.pos v] =>
      -- minimum frequency, or an anchor word `(0,k,k,k)`
      (decide (1512 ≤ v) && decide (v < 1656) && decide ((v - 1512) % 6 + 1 ≤ m)) ||
      (decide (v % 43 = 0) && decide (v / 43 < m) && decide (v < 258))
  | [.neg v] => decide (v = tIdx 0 0 (m + 1)) && decide (m + 1 ≤ 6)
  | _ => false

theorem chkUnit_sound {N m : ℕ} (H : Hyp D N m) {c : List Sat.Literal}
    (h : chkUnit m c = true) : (val D).satisfies c := by
  unfold chkUnit at h
  split at h
  · rename_i v
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · apply lit_pos (i := v) (by simp)
      have hv : v = tIdx ((v - 1512) / 36) ((v - 1512) / 6 % 6) ((v - 1512) % 6 + 1) := by
        unfold tIdx; omega
      show val D v
      rw [hv, val_thr _ _ _ (by omega) (by omega) (by omega) (by omega)]
      exact le_trans h3 (H.normal.minFreq _)
    · obtain ⟨k, hk'⟩ : ∃ k, v = 43 * k := ⟨v / 43, by omega⟩
      subst hk'
      have hk : k < 6 := by omega
      apply lit_pos (i := 43 * k) (by simp)
      have hw := H.normal.anchorWords ⟨k, hk⟩ (by simp only; omega)
      show val D (43 * k)
      rw [val_word _ (by omega)]
      have e : wordOf (43 * k) = fun i : Coord => if i = 0 then 0 else (⟨k, hk⟩ : Fin 6) := by
        interval_cases k <;> (funext i; fin_cases i <;> rfl)
      rw [e]; exact hw
  · rename_i v
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hm⟩ := h
    apply lit_neg (i := tIdx 0 0 (m + 1)) (by simp)
    rw [val_thr 0 0 (m + 1) (by norm_num) (by norm_num) (by omega) hm]
    have := H.normal.anchor
    have e : (f4 0, f6 0) = ((0 : Coord), (0 : Fin 6)) := rfl
    rw [e, this]; omega
  · simp at h

/-! ## Family 7: the sequential counter -/

/-- The `k`-th input (`k ≥ 1`) of the counter of coordinate `g`. -/
def inVar (g k : ℕ) : ℕ := tIdx g ((k - 1) / 6) ((k - 1) % 6 + 1)

/-- Is `v` a counter variable? -/
def isS (v : ℕ) : Bool := decide (1656 ≤ v) && decide (v < 1656 + 4 * 648)

def sg (v : ℕ) : ℕ := (v - 1656) / 648
def sk (v : ℕ) : ℕ := (v - 1656) % 648 / 18 + 1
def sj (v : ℕ) : ℕ := (v - 1656) % 18 + 1

theorem sIdx_decode (v : ℕ) (h1 : 1656 ≤ v) (h2 : v < 1656 + 4 * 648) :
    v = sIdx (sg v) (sk v) (sj v) ∧ sg v < 4 ∧ 1 ≤ sk v ∧ sk v ≤ 36 ∧ 1 ≤ sj v ∧ sj v ≤ 18 := by
  unfold sIdx sg sk sj; omega

theorem cnt_succ (g : Coord) (k : ℕ) :
    cnt D g (k + 1) = cnt D g k + if k % 6 + 1 ≤ freq D (g, f6 (k / 6)) then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : k % 6 + 1 ≤ freq D (g, f6 (k / 6))
  · simp only [h, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp)]
  · simp only [h, ↓reduceIte, Nat.add_zero]

theorem cnt_zero (g : Coord) : cnt D g 0 = 0 := by simp [cnt]

theorem val_inVar (g k : ℕ) (hg : g < 4) (hk1 : 1 ≤ k) (hk : k ≤ 36) :
    val D (inVar g k) ↔ (k - 1) % 6 + 1 ≤ freq D (f4 g, f6 ((k - 1) / 6)) := by
  unfold inVar
  rw [val_thr _ _ _ hg (by omega) (by omega) (by omega)]

theorem six_ind (f : ℕ) (hf : f ≤ 6) :
    (if 1 ≤ f then 1 else 0) + (if 2 ≤ f then 1 else 0) + (if 3 ≤ f then 1 else 0) +
      (if 4 ≤ f then 1 else 0) + (if 5 ≤ f then 1 else 0) + (if 6 ≤ f then 1 else 0) = f := by
  interval_cases f <;> simp

theorem cnt_block (g : Coord) (a : ℕ) (_ha : a < 6) (hf : freq D (g, f6 a) ≤ 6) :
    cnt D g (6 * a + 6) = cnt D g (6 * a) + freq D (g, f6 a) := by
  classical
  have step (k : ℕ) (hk : k < 6) : cnt D g (6 * a + k + 1) =
      cnt D g (6 * a + k) + if k + 1 ≤ freq D (g, f6 a) then 1 else 0 := by
    rw [cnt_succ, show (6 * a + k) % 6 = k by omega, show (6 * a + k) / 6 = a by omega]
  have s0 := step 0 (by norm_num)
  have s1 := step 1 (by norm_num)
  have s2 := step 2 (by norm_num)
  have s3 := step 3 (by norm_num)
  have s4 := step 4 (by norm_num)
  have s5 := step 5 (by norm_num)
  have hs := six_ind _ hf
  simp only [Nat.add_zero, zero_add] at s0
  rw [show 6 * a + 1 + 1 = 6 * a + 2 from rfl] at s1
  rw [show 6 * a + 2 + 1 = 6 * a + 3 from rfl] at s2
  rw [show 6 * a + 3 + 1 = 6 * a + 4 from rfl] at s3
  rw [show 6 * a + 4 + 1 = 6 * a + 5 from rfl] at s4
  rw [show 6 * a + 5 + 1 = 6 * a + 6 from rfl] at s5
  norm_num at s1 s2 s3 s4 s5 hs
  omega

theorem cnt_total (hL : Linear D) (g : Coord) : cnt D g 36 = D.card := by
  have hs := sum_freq D g
  rw [Fin.sum_univ_six] at hs
  have b0 := cnt_block (D := D) g 0 (by norm_num) (freq_le_six hL _)
  have b1 := cnt_block (D := D) g 1 (by norm_num) (freq_le_six hL _)
  have b2 := cnt_block (D := D) g 2 (by norm_num) (freq_le_six hL _)
  have b3 := cnt_block (D := D) g 3 (by norm_num) (freq_le_six hL _)
  have b4 := cnt_block (D := D) g 4 (by norm_num) (freq_le_six hL _)
  have b5 := cnt_block (D := D) g 5 (by norm_num) (freq_le_six hL _)
  norm_num [cnt_zero] at b0 b1 b2 b3 b4 b5
  have e0 : f6 0 = 0 := rfl
  have e1 : f6 1 = 1 := rfl
  have e2 : f6 2 = 2 := rfl
  have e3 : f6 3 = 3 := rfl
  have e4 : f6 4 = 4 := rfl
  have e5 : f6 5 = 5 := rfl
  rw [e0] at b0; rw [e1] at b1; rw [e2] at b2; rw [e3] at b3; rw [e4] at b4; rw [e5] at b5
  omega

theorem mem1 {α : Type*} {a : α} {l : List α} : a ∈ a :: l := by simp
theorem mem2 {α : Type*} {a b : α} {l : List α} : b ∈ a :: b :: l := by simp
theorem mem3 {α : Type*} {a b c : α} {l : List α} : c ∈ a :: b :: c :: l := by simp

/-- Two-literal counter clauses. -/
def chkC2 : Sat.Literal → Sat.Literal → Bool
  | .neg x, .pos s =>
      -- `[-x_k, S(k,1)]`, `[-S(k-1,j), S(k,j)]` or `[-S(1,1), x_1]`
      (isS s && ((decide (sj s = 1) && decide (x = inVar (sg s) (sk s))) ||
        (decide (2 ≤ sk s) && decide (x = sIdx (sg s) (sk s - 1) (sj s))))) ||
      (isS x && decide (sk x = 1) && decide (sj x = 1) && decide (s = inVar (sg x) 1))
  | _, _ => false

/-- One-literal counter clauses. -/
def chkC1 (N : ℕ) : Sat.Literal → Bool
  | .neg s =>
      -- `[-S(1,j)]` for `j ≥ 2`, or the total `[-S(36,N+1)]`
      isS s && ((decide (sk s = 1) && decide (2 ≤ sj s)) ||
        (decide (sk s = 36) && decide (sj s = N + 1)))
  | .pos s => isS s && decide (sk s = 36) && decide (sj s = N)

/-- Three-literal counter clauses. -/
def chkC3 : Sat.Literal → Sat.Literal → Sat.Literal → Bool
  | .neg s', .neg x, .pos s =>
      -- `[-S(k-1,j-1), -x_k, S(k,j)]`
      isS s && decide (2 ≤ sk s) && decide (2 ≤ sj s) &&
        decide (s' = sIdx (sg s) (sk s - 1) (sj s - 1)) && decide (x = inVar (sg s) (sk s))
  | .neg s, .pos s', .pos y =>
      -- `[-S(k,j), S(k-1,j), x_k]` or `[-S(k,j), S(k-1,j), S(k-1,j-1)]`
      isS s && decide (2 ≤ sk s) && decide (s' = sIdx (sg s) (sk s - 1) (sj s)) &&
        (decide (y = inVar (sg s) (sk s)) ||
          (decide (2 ≤ sj s) && decide (y = sIdx (sg s) (sk s - 1) (sj s - 1))))
  | _, _, _ => false

def chkCount (N : ℕ) : List Sat.Literal → Bool
  | [l] => chkC1 N l
  | [l1, l2] => chkC2 l1 l2
  | [l1, l2, l3] => chkC3 l1 l2 l3
  | _ => false

/-- Counter step in terms of the explicit threshold. -/
theorem cnt_step {g : Coord} {k : ℕ} (hk1 : 1 ≤ k) :
    cnt D g k = cnt D g (k - 1) +
      if (k - 1) % 6 + 1 ≤ freq D (g, f6 ((k - 1) / 6)) then 1 else 0 := by
  have := cnt_succ (D := D) g (k - 1)
  rwa [show k - 1 + 1 = k by omega] at this

theorem chkC2_sound {l1 l2 : Sat.Literal} (h : chkC2 l1 l2 = true) :
    (val D).satisfies [l1, l2] := by
  cases l1 with
  | pos x => simp [chkC2] at h
  | neg x =>
  cases l2 with
  | neg s => simp [chkC2] at h
  | pos s =>
  simp only [chkC2, isS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨h1, h2⟩, hc⟩ | ⟨⟨⟨⟨h1, h2⟩, hk⟩, hj⟩, hse⟩
  · obtain ⟨hs, hg, hk1, hk, hj1, hj⟩ := sIdx_decode s h1 h2
    have hS : val D s ↔ sj s ≤ cnt D (f4 (sg s)) (sk s) := by
      rw [hs, val_cnt _ _ _ hg hk1 hk hj1 hj]; rw [← hs]
    rcases hc with ⟨hj1', hxe⟩ | ⟨hk2, hxe⟩
    · by_cases hx : val D x
      · refine lit_pos mem2 (hS.mpr ?_)
        rw [hxe, val_inVar _ _ hg hk1 hk] at hx
        rw [hj1', cnt_step hk1]; simp only [hx, ↓reduceIte]; omega
      · exact lit_neg mem1 hx
    · by_cases hx : val D x
      · refine lit_pos mem2 (hS.mpr ?_)
        rw [hxe, val_cnt _ _ _ hg (by omega) (by omega) hj1 hj] at hx
        rw [cnt_step hk1]; omega
      · exact lit_neg mem1 hx
  · obtain ⟨hs, hg, -, -, -, -⟩ := sIdx_decode x h1 h2
    by_cases hX : val D x
    · refine lit_pos mem2 ?_
      rw [hs, hk, hj, val_cnt _ _ _ hg le_rfl (by norm_num) le_rfl (by norm_num)] at hX
      rw [hse, val_inVar _ _ hg le_rfl (by norm_num)]
      rw [cnt_step le_rfl, show 1 - 1 = 0 from rfl, cnt_zero] at hX
      by_contra hn; simp only [hn, ↓reduceIte] at hX; omega
    · exact lit_neg mem1 hX

theorem chkC1_sound {N m : ℕ} (H : Hyp D N m) {l : Sat.Literal} (h : chkC1 N l = true) :
    (val D).satisfies [l] := by
  cases l with
  | neg s =>
    simp only [chkC1, isS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, hc⟩ := h
    obtain ⟨hs, hg, hk1, hk, hj1, hj⟩ := sIdx_decode s h1 h2
    refine lit_neg mem1 ?_
    rw [hs, val_cnt _ _ _ hg hk1 hk hj1 hj]
    rcases hc with ⟨hk', hj'⟩ | ⟨hk', hj'⟩
    · rw [hk', cnt_step le_rfl, show 1 - 1 = 0 from rfl, cnt_zero]; split_ifs <;> omega
    · rw [hk', cnt_total H.linear, H.card]; omega
  | pos s =>
    simp only [chkC1, isS, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, hk'⟩, hj'⟩ := h
    obtain ⟨hs, hg, hk1, hk, hj1, hj⟩ := sIdx_decode s h1 h2
    refine lit_pos mem1 ?_
    rw [hs, val_cnt _ _ _ hg hk1 hk hj1 hj, hk', cnt_total H.linear, H.card]; omega

theorem chkC3_sound {l1 l2 l3 : Sat.Literal} (h : chkC3 l1 l2 l3 = true) :
    (val D).satisfies [l1, l2, l3] := by
  cases l1 with
  | pos _ => simp [chkC3] at h
  | neg a =>
  cases l3 with
  | neg _ => cases l2 <;> simp [chkC3] at h
  | pos c =>
  cases l2 with
  | neg x =>
    -- [-S(k-1,j-1), -x_k, S(k,j)]
    simp only [chkC3, isS, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, hk2⟩, hj2⟩, hae⟩, hxe⟩ := h
    obtain ⟨hs, hg, hk1, hk, hj1, hj⟩ := sIdx_decode c h1 h2
    by_cases hA : val D a
    · by_cases hX : val D x
      · refine lit_pos mem3 ?_
        rw [hae, val_cnt _ _ _ hg (by omega) (by omega) (by omega) (by omega)] at hA
        rw [hxe, val_inVar _ _ hg hk1 hk] at hX
        rw [hs, val_cnt _ _ _ hg hk1 hk hj1 hj, cnt_step hk1]
        simp only [hX, ↓reduceIte]; omega
      · exact lit_neg mem2 hX
    · exact lit_neg mem1 hA
  | pos b =>
    -- [-S(k,j), S(k-1,j), y]
    simp only [chkC3, isS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, hk2⟩, hbe⟩, hc⟩ := h
    obtain ⟨hs, hg, hk1, hk, hj1, hj⟩ := sIdx_decode a h1 h2
    by_cases hS : val D a
    · by_cases hP : val D b
      · exact lit_pos mem2 hP
      · rw [hs, val_cnt _ _ _ hg hk1 hk hj1 hj, cnt_step hk1] at hS
        rw [hbe, val_cnt _ _ _ hg (by omega) (by omega) hj1 hj] at hP
        rcases hc with hce | ⟨hj2, hce⟩
        · refine lit_pos mem3 ?_
          rw [hce, val_inVar _ _ hg hk1 hk]
          by_contra hn; simp only [hn, ↓reduceIte] at hS; omega
        · refine lit_pos mem3 ?_
          rw [hce, val_cnt _ _ _ hg (by omega) (by omega) (by omega) (by omega)]
          split_ifs at hS <;> omega
    · exact lit_neg mem1 hS

theorem chkCount_sound {N m : ℕ} (H : Hyp D N m) {c : List Sat.Literal}
    (h : chkCount N c = true) : (val D).satisfies c := by
  match c, h with
  | [l], h => exact chkC1_sound H h
  | [l1, l2], h => exact chkC2_sound h
  | [l1, l2, l3], h => exact chkC3_sound h
  | [], h => simp [chkCount] at h
  | _ :: _ :: _ :: _ :: _, h => simp [chkCount] at h

/-! ## Family 8: candidate rectangles -/

/-- An unused pair with bounded frequencies forces every common candidate in one
remaining coordinate to have large frequency. -/
theorem candidate_freq_bound (hL : Linear D) (hS : Saturated D) {x y : Label 6} {k l : Coord}
    (hxy : x.1 ≠ y.1) (hxk : x.1 ≠ k) (hxl : x.1 ≠ l) (hyk : y.1 ≠ k) (hyl : y.1 ≠ l)
    (hkl : k ≠ l) (hnot : ¬ Used D x y) {z : Fin 6} (hzx : ¬ Used D x (k, z))
    (hzy : ¬ Used D y (k, z)) (C : Finset (Fin 6))
    (hC : ∀ c ∈ C, Used D x (l, c) ∧ Used D y (l, c)) :
    6 + C.card ≤ freq D (k, z) + freq D x + freq D y := by
  classical
  have hz : z ∈ candidates D x y k := (mem_candidates hxk hyk).2 ⟨hzx, hzy⟩
  have hall : ∀ b ∈ candidates D x y l, Used D (k, z) (l, b) := fun b hb =>
    candidate_rectangle hS hxy hxk hxl hyk hyl hkl hnot hz hb
  have h1 := card_candidates_le_freq hL hkl hall
  have hpart : (candidates D x y l).card + (neighbors D x l ∪ neighbors D y l).card = 6 := by
    have hsub : neighbors D x l ∪ neighbors D y l ⊆ univ := subset_univ _
    unfold candidates
    rw [card_sdiff_of_subset hsub]
    have := card_le_card hsub
    simp only [card_univ, Fintype.card_fin] at this ⊢
    omega
  have hCsub : C ⊆ neighbors D x l ∩ neighbors D y l := by
    intro c hc
    exact mem_inter.mpr ⟨(mem_neighbors hxl).2 (hC c hc).1, (mem_neighbors hyl).2 (hC c hc).2⟩
  have hi := card_le_card hCsub
  have hu := card_union_add_card_inter (neighbors D x l) (neighbors D y l)
  rw [card_neighbors hL hxl, card_neighbors hL hyl] at hu
  omega


/-- The common-neighbour literals for the values in `cs`. -/
def commonLits (i j ll a b : ℕ) : List ℕ → List Sat.Literal
  | [] => []
  | c :: cs => .neg (pv i ll a c) :: .neg (pv j ll b c) :: commonLits i j ll a b cs

/-- `[P(x,y), T(x,da+1), T(y,db+1), commons…, P(x,(kk,z)), P(y,(kk,z)), T((kk,z),need)]`. -/
def genCD (p a b da db kk z : ℕ) (cs : List ℕ) : List Sat.Literal :=
  [.pos (pIdx p a b), .pos (tIdx (pI p) a (da + 1)), .pos (tIdx (pJ p) b (db + 1))] ++
    commonLits (pI p) (pJ p) (6 - pI p - pJ p - kk) a b cs ++
    [.pos (pv (pI p) kk a z), .pos (pv (pJ p) kk b z),
     .pos (tIdx kk z (6 - da - db + cs.length))]

/-- The value of a common neighbour read from its pair variable. -/
def commonOf (i ll q : ℕ) : ℕ := if i < ll then (q - 1296) % 6 else (q - 1296) / 6 % 6

/-- Shared part of the candidate checker once the commons are read. -/
def chkCDcore (c : List Sat.Literal) (q t1 t2 tz : ℕ) (cs : List ℕ) : Bool :=
  let p := (q - 1296) / 36
  let a := (q - 1296) / 6 % 6
  let b := (q - 1296) % 6
  let da := (t1 - 1512) % 6
  let db := (t2 - 1512) % 6
  let kk := (tz - 1512) / 36
  let z := (tz - 1512) / 6 % 6
  decide (1296 ≤ q) && decide (q < 1512) && decide (1512 ≤ tz) && decide (tz < 1656) &&
    decide (kk ≠ pI p) && decide (kk ≠ pJ p) && decide (da + db ≤ 6) &&
    decide (1 ≤ 6 - da - db + cs.length) && decide (6 - da - db + cs.length ≤ 6) &&
    decide (da + 1 ≤ 6) && decide (db + 1 ≤ 6) && decide cs.Nodup &&
    cs.all (fun c => decide (c < 6)) &&
    clEqb c (genCD p a b da db kk z cs)

def chkCD : List Sat.Literal → Bool
  | [.pos q, .pos t1, .pos t2, l3, l4, .pos tz] =>
      chkCDcore [.pos q, .pos t1, .pos t2, l3, l4, .pos tz] q t1 t2 tz []
  | [.pos q, .pos t1, .pos t2, .neg c1, l4, l5, l6, .pos tz] =>
      let i := pI ((q - 1296) / 36)
      let ll := 6 - i - pJ ((q - 1296) / 36) - (tz - 1512) / 36
      chkCDcore [.pos q, .pos t1, .pos t2, .neg c1, l4, l5, l6, .pos tz] q t1 t2 tz
        [commonOf i ll c1]
  | [.pos q, .pos t1, .pos t2, .neg c1, l4, .neg c2, l6, l7, l8, .pos tz] =>
      let i := pI ((q - 1296) / 36)
      let ll := 6 - i - pJ ((q - 1296) / 36) - (tz - 1512) / 36
      chkCDcore [.pos q, .pos t1, .pos t2, .neg c1, l4, .neg c2, l6, l7, l8, .pos tz] q t1 t2 tz
        [commonOf i ll c1, commonOf i ll c2]
  | _ => false

theorem commonLits_mem {i j ll a b : ℕ} {cs : List ℕ} {c : ℕ} (hc : c ∈ cs) :
    Sat.Literal.neg (pv i ll a c) ∈ commonLits i j ll a b cs ∧
      Sat.Literal.neg (pv j ll b c) ∈ commonLits i j ll a b cs := by
  induction cs with
  | nil => simp at hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · simp [commonLits]
    · obtain ⟨h1, h2⟩ := ih hc
      exact ⟨by simp [commonLits, h1], by simp [commonLits, h2]⟩

theorem genCD_sound (hL : Linear D) (hS : Saturated D) (p a b da db kk z : ℕ) (cs : List ℕ)
    (hp : p < 6) (ha : a < 6) (hb : b < 6) (hkk : kk < 4) (hz : z < 6)
    (hki : kk ≠ pI p) (hkj : kk ≠ pJ p) (hdd : da + db ≤ 6) (hda : da + 1 ≤ 6)
    (hdb : db + 1 ≤ 6) (hn1 : 1 ≤ 6 - da - db + cs.length) (hn : 6 - da - db + cs.length ≤ 6)
    (hnd : cs.Nodup) (hcs : ∀ c ∈ cs, c < 6) :
    (val D).satisfies (genCD p a b da db kk z cs) := by
  classical
  set i := pI p with hi_def
  set j := pJ p with hj_def
  set ll := 6 - i - j - kk with hll
  have hi4 : i < 4 := pI_lt p
  have hj4 : j < 4 := pJ_lt p
  have hij : i < j := pI_lt_pJ p hp
  have hll4 : ll < 4 := by omega
  have hli : ll ≠ i := by omega
  have hlj : ll ≠ j := by omega
  have hlk : ll ≠ kk := by
    -- the four coordinates are distinct and sum to 6
    intro h; omega
  by_contra hfalse
  -- every literal is false
  have lit (l : Sat.Literal) (hl : l ∈ genCD p a b da db kk z cs) : ¬ LitTrue (val D) l :=
    fun h => hfalse (satisfies_of_mem hl h)
  have hxy : ¬ Used D (f4 i, f6 a) (f4 j, f6 b) := by
    have := lit (.pos (pIdx p a b)) (by simp [genCD])
    simp only [LitTrue] at this
    rwa [val_pair _ _ _ hp ha hb] at this
  have hfx : freq D (f4 i, f6 a) ≤ da := by
    have := lit (.pos (tIdx i a (da + 1))) (by simp [genCD, i])
    simp only [LitTrue] at this
    rw [val_thr _ _ _ hi4 ha (by omega) hda] at this; omega
  have hfy : freq D (f4 j, f6 b) ≤ db := by
    have := lit (.pos (tIdx j b (db + 1))) (by simp [genCD, j])
    simp only [LitTrue] at this
    rw [val_thr _ _ _ hj4 hb (by omega) hdb] at this; omega
  have hzx : ¬ Used D (f4 i, f6 a) (f4 kk, f6 z) := by
    have := lit (.pos (pv i kk a z)) (by simp [genCD, i])
    simp only [LitTrue] at this
    rwa [val_pv _ _ _ _ hi4 hkk (Ne.symm hki) ha hz] at this
  have hzy : ¬ Used D (f4 j, f6 b) (f4 kk, f6 z) := by
    have := lit (.pos (pv j kk b z)) (by simp [genCD, j])
    simp only [LitTrue] at this
    rwa [val_pv _ _ _ _ hj4 hkk (Ne.symm hkj) hb hz] at this
  have hfz : freq D (f4 kk, f6 z) < 6 - da - db + cs.length := by
    have := lit (.pos (tIdx kk z (6 - da - db + cs.length))) (by simp [genCD])
    simp only [LitTrue] at this
    rw [val_thr _ _ _ hkk hz hn1 hn] at this; omega
  have hcom (c : ℕ) (hc : c ∈ cs) :
      Used D (f4 i, f6 a) (f4 ll, f6 c) ∧ Used D (f4 j, f6 b) (f4 ll, f6 c) := by
    obtain ⟨m1, m2⟩ := commonLits_mem (i := i) (j := j) (ll := ll) (a := a) (b := b) hc
    have l1 := lit _ (by simp only [genCD, List.mem_append]; exact Or.inl (Or.inr m1))
    have l2 := lit _ (by simp only [genCD, List.mem_append]; exact Or.inl (Or.inr m2))
    simp only [LitTrue, not_not] at l1 l2
    exact ⟨(val_pv _ _ _ _ hi4 hll4 (Ne.symm hli) ha (hcs c hc)).mp l1,
      (val_pv _ _ _ _ hj4 hll4 (Ne.symm hlj) hb (hcs c hc)).mp l2⟩
  let C : Finset (Fin 6) := (cs.map f6).toFinset
  have hCcard : C.card = cs.length := by
    rw [List.toFinset_card_of_nodup]
    · simp
    · apply List.Nodup.map_on _ hnd
      intro x hx y hy hxy
      have := congrArg Fin.val hxy
      rwa [f6_val_lt x (hcs x hx), f6_val_lt y (hcs y hy)] at this
  have hC : ∀ c ∈ C, Used D (f4 i, f6 a) (f4 ll, c) ∧ Used D (f4 j, f6 b) (f4 ll, c) := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact hcom c' hc'
  have key := candidate_freq_bound (D := D) hL hS (x := (f4 i, f6 a)) (y := (f4 j, f6 b))
    (k := f4 kk) (l := f4 ll) (f4_ne hi4 hj4 (ne_of_lt hij)) (f4_ne hi4 hkk (Ne.symm hki))
    (f4_ne hi4 hll4 (Ne.symm hli)) (f4_ne hj4 hkk (Ne.symm hkj)) (f4_ne hj4 hll4 (Ne.symm hlj))
    (f4_ne hkk hll4 (Ne.symm hlk)) hxy hzx hzy C hC
  rw [hCcard] at key
  omega

theorem chkCD_sound (hL : Linear D) (hS : Saturated D) {c : List Sat.Literal}
    (h : chkCD c = true) : (val D).satisfies c := by
  have core : ∀ (l : List Sat.Literal) q t1 t2 tz (cs : List ℕ),
      chkCDcore l q t1 t2 tz cs = true → (val D).satisfies l := by
    intro l q t1 t2 tz cs h
    simp only [chkCDcore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
      he⟩ := h
    rw [clEqb_eq he]
    exact genCD_sound hL hS _ _ _ _ _ _ _ cs (by omega) (by omega) (by omega) (by omega)
      (by omega) h5 h6 h7 h10 h11 h8 h9 h12 (fun c hc => by simpa using h13 c hc)
  unfold chkCD at h
  split at h
  · exact core _ _ _ _ _ _ h
  · exact core _ _ _ _ _ _ h
  · exact core _ _ _ _ _ _ h
  · simp at h

/-! ## Family 9: sorted free labels -/

def chkSort (m : ℕ) : List Sat.Literal → Bool
  | [.neg t, .pos t'] =>
      let g := (t - 1512) / 36
      let a := (t - 1512) / 6 % 6
      decide (1512 ≤ t) && decide (t < 1656) && decide (a + 1 < 6) && decide (t' = t + 6) &&
        ((decide (g = 0) && decide (1 ≤ a)) || (decide (g ≠ 0) && decide (m ≤ a)) ||
          (decide (g = 1) && decide (a + 1 < m)))
  | _ => false

theorem chkSort_sound {N m : ℕ} (H : Hyp D N m) {c : List Sat.Literal}
    (h : chkSort m c = true) : (val D).satisfies c := by
  unfold chkSort at h
  split at h
  · rename_i t t'
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩, hc⟩ := h
    set g := (t - 1512) / 36
    set a := (t - 1512) / 6 % 6
    set d := (t - 1512) % 6 + 1
    have ht : t = tIdx g a d := by unfold tIdx; omega
    have ht' : t + 6 = tIdx g (a + 1) d := by unfold tIdx; omega
    by_cases hT : val D t
    · apply lit_pos (i := t + 6) (by simp)
      rw [ht] at hT
      rw [ht']
      rw [val_thr _ _ _ (by omega) (by omega) (by omega) (by omega)] at hT ⊢
      have hle : freq D (f4 g, f6 a) ≤ freq D (f4 g, f6 (a + 1)) := by
        have hav : (f6 a : ℕ) = a := f6_val_lt a (by omega)
        have ea : f6 a ≤ f6 (a + 1) := by
          rw [Fin.le_iff_val_le_val, hav, f6_val_lt (a + 1) (by omega)]
          omega
        rcases hc with (⟨hg, ha⟩ | ⟨hg, ha⟩) | ⟨hg, ha⟩
        · have e : f4 g = 0 := by rw [hg]; rfl
          rw [e]
          exact H.normal.sort0 _ _ (by rw [hav]; omega) ea
        · have e : f4 g ≠ 0 := by
            intro e; apply hg; have := congrArg Fin.val e
            rw [f4_val_lt g (by omega)] at this; exact this
          exact H.normal.sortG _ e _ _ (by rw [hav]; omega) ea
        · have e : f4 g = 1 := by rw [hg]; rfl
          rw [e]
          exact H.normal.sortAnchor _ _ (by rw [f6_val_lt (a + 1) (by omega)]; omega) ea
      omega
    · exact lit_neg (i := t) (by simp) hT
  · simp at h

/-! ## The complete checker -/

/-- Accept a clause of the size-`N`, minimum-`m` formula. -/
def okClause (N m : ℕ) (c : List Sat.Literal) : Bool :=
  chkWP c || chkSup c || chkColl c || chkCand c || chkThr c || chkUnit m c ||
    chkCount N c || chkCD c || chkSort m c

theorem okClause_sound {N m : ℕ} (H : Hyp D N m) {c : List Sat.Literal}
    (h : okClause N m c = true) : (val D).satisfies c := by
  simp only [okClause, Bool.or_eq_true] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact chkWP_sound h
  · exact chkSup_sound h
  · exact chkColl_sound H.linear h
  · exact chkCand_sound H.saturated h
  · exact chkThr_sound H.linear h
  · exact chkUnit_sound H h
  · exact chkCount_sound H h
  · exact chkCD_sound H.linear H.saturated h
  · exact chkSort_sound H h

/-- A formula all of whose clauses pass the checker is satisfied by every normalized design. -/
theorem fmla_sound {N m : ℕ} (H : Hyp D N m) (f : Sat.Fmla)
    (h : f.all (okClause N m) = true) : (val D).satisfies_fmla f :=
  ⟨fun c hc => okClause_sound H (List.all_eq_true.mp h c hc)⟩

/-- The link: an unsatisfiable formula whose clauses all pass the checker rules out every
linear saturated design of size `N` with minimum frequency `m`. -/
theorem no_design_of_refutation {N m : ℕ} (f : Sat.Fmla) (hf : f.proof [])
    (hok : f.all (okClause N m) = true) {D : Design 6} (hL : Linear D) (hS : Saturated D)
    (hC : D.card = N) (hmin : ∀ x, m ≤ freq D x) {x : Label 6} (hx : freq D x = m) : False := by
  obtain ⟨D', h1, h2, h3, h4⟩ := exists_normal hL hS hmin hx
  exact hf (val D') (fmla_sound ⟨h1, h2, h3.trans hC, h4⟩ f hok)

end LatinGap.Small

#print axioms LatinGap.Small.no_design_of_refutation
