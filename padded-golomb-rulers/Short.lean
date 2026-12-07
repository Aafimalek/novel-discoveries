import Spacing
import SparseCore

/-!
# Short distances on the literal cut word

`shortBound` proves `ShortBound` (stated in `Uniform.lean`): at every height
`h ≥ 16`, every terminal count `t` and every `0 < d ≤ 3h`, the burden of the
literal word is below `d`.
-/

namespace Golomb.AW

/-- The list `x, x+e₀, x+e₀+e₁, …`. -/
def fromDiffs : Nat → List Nat → List Nat
  | x, [] => [x]
  | x, e::δ => x :: fromDiffs (x+e) δ

/-- Sums of adjacent entries. -/
def adjSums : List Nat → List Nat
  | x::y::r => (x+y) :: adjSums (y::r)
  | _ => []

/-- Every three consecutive entries sum to more than `D`. -/
def triSpaced (D : Nat) : List Nat → Prop
  | a::b::c::r => D < a+b+c ∧ triSpaced D (b::c::r)
  | _ => True

theorem fromDiffs_ge (x : Nat) (δ : List Nat) : ∀ y ∈ fromDiffs x δ, x ≤ y := by
  induction δ generalizing x with
  | nil => simp [fromDiffs]
  | cons e δ ih =>
    intro y hy
    simp only [fromDiffs, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Nat.le_refl _
    · have := ih _ y hy; omega

theorem tri_tail {D a : Nat} {l : List Nat} (h : triSpaced D (a::l)) : triSpaced D l := by
  match l, h with
  | [], _ => trivial
  | [_], _ => trivial
  | _::_::_, h => exact h.2

theorem headBound (D d x e : Nat) (δ : List Nat) (pos : 0<d) (hD : d ≤ D)
    (tri : triSpaced D (e::δ)) :
    (if (fromDiffs (x+e) δ).contains (x+d) = true then 1 else 0) + (adjSums δ).count d ≤
      (if e = d then 1 else 0) + (adjSums (e::δ)).count d := by
  have nz : d ≠ 0 := by omega
  match δ, tri with
  | [], _ =>
    simp only [fromDiffs, adjSums, List.count_cons, List.count_nil, List.contains_cons,
      List.contains_nil, beq_iff_eq, Bool.or_false]
    (repeat' split) <;> simp_all <;> omega
  | [e₁], _ =>
    simp only [fromDiffs, adjSums, List.count_cons, List.count_nil, List.contains_cons,
      List.contains_nil, beq_iff_eq, Bool.or_false, Bool.or_eq_true]
    (repeat' split) <;> simp_all <;> omega
  | e₁::e₂::r, tri =>
    have big := tri.1
    have far : ∀ y ∈ fromDiffs (x+e+e₁+e₂) r, x+d < y := by
      intro y hy; have := fromDiffs_ge _ _ y hy; omega
    have h3 : (fromDiffs (x+e+e₁+e₂) r).contains (x+d) = false := by
      cases hc : (fromDiffs (x+e+e₁+e₂) r).contains (x+d)
      · rfl
      · have := far _ (List.contains_iff_mem.mp hc); omega
    simp only [fromDiffs, adjSums, List.count_cons, List.contains_cons, beq_iff_eq,
      Bool.or_eq_true, h3, Bool.or_false]
    (repeat' split) <;> simp_all <;> omega

/-- Hole pairs at a short distance come only from one or two consecutive gaps. -/
theorem pairsBound (D d x : Nat) (δ : List Nat) (pos : 0<d) (hD : d ≤ D)
    (tri : triSpaced D δ) :
    (fromDiffs x δ).countP (fun y => (fromDiffs x δ).contains (y+d)) ≤
      δ.count d + (adjSums δ).count d := by
  have nz : d ≠ 0 := by omega
  induction δ generalizing x with
  | nil => simp [fromDiffs, nz]
  | cons e δ ih =>
    have rest := ih (x+e) (tri_tail tri)
    have head := headBound D d x e δ pos hD tri
    have tailEq : (fromDiffs (x+e) δ).countP (fun y => (x::fromDiffs (x+e) δ).contains (y+d)) =
        (fromDiffs (x+e) δ).countP (fun y => (fromDiffs (x+e) δ).contains (y+d)) := by
      apply List.countP_congr
      intro y hy
      have := fromDiffs_ge _ _ y hy
      have ne : ¬ y+d = x := by omega
      simp [List.contains_cons, ne]
    have selfEq : (x::fromDiffs (x+e) δ).contains (x+d) = (fromDiffs (x+e) δ).contains (x+d) := by
      simp [List.contains_cons, nz]
    simp only [fromDiffs]
    rw [List.countP_cons, tailEq, selfEq, List.count_cons]
    simp only [beq_iff_eq] at head ⊢
    omega

theorem fromDiffs_le (x : Nat) (δ : List Nat) : ∀ y ∈ fromDiffs x δ, y ≤ x + δ.sum := by
  induction δ generalizing x with
  | nil => simp [fromDiffs]
  | cons e δ ih =>
    intro y hy
    simp only [fromDiffs, List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp only [List.sum_cons]; omega
    · have := ih _ y hy; simp only [List.sum_cons]; omega

theorem fromDiffs_snoc (z e : Nat) (u : List Nat) :
    fromDiffs z (u ++ [e]) = fromDiffs z u ++ [z + u.sum + e] := by
  induction u generalizing z with
  | nil => simp [fromDiffs]
  | cons a u ih => simp [fromDiffs, ih, Nat.add_assoc]

theorem fromDiffs_mirror (x C : Nat) (δ : List Nat) (hC : x + δ.sum ≤ C) :
    (fromDiffs x δ).map (C - ·) = (fromDiffs (C - x - δ.sum) δ.reverse).reverse := by
  induction δ generalizing x with
  | nil => simp [fromDiffs]
  | cons e δ ih =>
    simp only [List.sum_cons] at hC
    simp only [fromDiffs, List.map_cons, List.reverse_cons, fromDiffs_snoc, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.sum_reverse]
    rw [ih (x+e) (by omega)]
    simp only [List.sum_cons, List.cons.injEq, and_true]
    constructor
    · omega
    · try (congr 2; omega)

/-- Holes within distance d of the left end: only the first two can qualify. -/
theorem leftBound (x e₁ e₂ d : Nat) (r : List Nat) (far : d ≤ x+e₁+e₂) :
    (fromDiffs x (e₁::e₂::r)).countP (fun y => decide (y<d)) ≤
      (if x<d then 1 else 0) + (if x+e₁<d then 1 else 0) := by
  have zero : (fromDiffs (x+e₁+e₂) r).countP (fun y => decide (y<d)) = 0 := by
    rw [List.countP_eq_zero]
    intro y hy; have := fromDiffs_ge _ _ y hy; simp; omega
  simp only [fromDiffs, List.countP_cons, zero]
  (repeat' split) <;> simp_all <;> omega

theorem leftBoundLe (x e₁ e₂ d : Nat) (r : List Nat) (far : d < x+e₁+e₂) :
    (fromDiffs x (e₁::e₂::r)).countP (fun y => decide (y≤d)) ≤
      (if x≤d then 1 else 0) + (if x+e₁≤d then 1 else 0) := by
  have zero : (fromDiffs (x+e₁+e₂) r).countP (fun y => decide (y≤d)) = 0 := by
    rw [List.countP_eq_zero]
    intro y hy; have := fromDiffs_ge _ _ y hy; simp; omega
  simp only [fromDiffs, List.countP_cons, zero]
  (repeat' split) <;> simp_all <;> omega

/-- Holes within distance d of the right end, counted from the mirror image. -/
theorem rightEq (x C d : Nat) (δ : List Nat) (hC : x + δ.sum ≤ C) :
    (fromDiffs x δ).countP (fun y => decide (C-d ≤ y)) =
      (fromDiffs (C - x - δ.sum) δ.reverse).countP (fun y => decide (y ≤ d)) := by
  rw [← List.countP_reverse (l := (fromDiffs (C - x - δ.sum) δ.reverse)), ← fromDiffs_mirror x C δ hC, List.countP_map]
  apply List.countP_congr
  intro y hy
  have := fromDiffs_le x δ y hy
  simp only [Function.comp_def, decide_eq_true_eq]
  omega

theorem positions_fromDiffs (p n : Nat) (ns : List Nat) (ne : ns ≠ []) :
    positions p (n::ns) = fromDiffs (p+n) (ns.dropLast.map (·+1)) := by
  induction ns generalizing p n with
  | nil => contradiction
  | cons a ns ih =>
    cases ns with
    | nil => simp [positions, fromDiffs]
    | cons b ns =>
      rw [positions, ih (p+n+1) a (by simp)]
      simp [fromDiffs, Nat.add_assoc, Nat.add_comm 1 a]

theorem tri_suffix {D : Nat} (l m : List Nat) (h : triSpaced D (l ++ m)) : triSpaced D m := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ih (tri_tail h)

theorem tri_dropLast {D : Nat} (l : List Nat) (z : Nat) (h : triSpaced D (l ++ [z])) :
    triSpaced D l := by
  match l, h with
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | a::b::c::r, h =>
    refine ⟨h.1, ?_⟩
    exact tri_dropLast (b::c::r) z h.2

theorem tri_last3 {D : Nat} (l : List Nat) (p q r : Nat) (h : triSpaced D (l ++ [p, q, r])) :
    D < p+q+r := (tri_suffix l _ h).1

theorem holes_nodup (w : List Bool) : (holes w).Nodup :=
  (List.nodup_range).filter _

theorem holes_lt (w : List Bool) : ∀ x ∈ holes w, x < w.length := by
  intro x hx; simp [holes] at hx; exact hx.1

/-- Every word is the certificate word of its own holes. -/
theorem word_eq_certificate (w : List Bool) (ne : w ≠ []) :
    w = certificateWord (w.length-1) (holes w) := by
  have len : (certificateWord (w.length-1) (holes w)).length = w.length := by
    simp [certificateWord]; cases w <;> simp_all
  apply List.ext_getElem len.symm
  intro i h1 h2
  simp only [certificateWord, List.getElem_map, List.getElem_range]
  cases e : w[i]
  · have : i ∈ holes w := by simp [holes, h1, e]
    simp [List.contains_iff_mem.mpr this, this]
  · have : i ∉ holes w := by simp [holes, h1, e]
    have c : (holes w).contains i = false := by
      cases hc : (holes w).contains i
      · rfl
      · exact absurd (List.contains_iff_mem.mp hc) this
    simp [c, this]

theorem pred_succ_map (l : List Nat) (pos : ∀ g ∈ l, 1 ≤ g) : (l.map (·-1)).map (·+1) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := pos a (by simp)
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by omega, ih (fun x hx => pos x (by simp [hx]))⟩

theorem pred_sum (l : List Nat) (pos : ∀ g ∈ l, 1 ≤ g) : (l.map (·-1)).sum + l.length = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := pos a (by simp)
    have := ih (fun x hx => pos x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **Generic short-distance burden bound.** For a gap list whose consecutive
triples exceed `D`, the burden at `d ≤ D` is at most the number of interior
gaps and interior adjacent pairs equal to `d`, plus the end contributions. -/
theorem shortGeneric (D d a b c x' y z : Nat) (mid : List Nat)
    (pos : ∀ g ∈ a :: b :: c :: (mid ++ [x', y, z]), 2 ≤ g)
    (tri : triSpaced D (a :: b :: c :: (mid ++ [x', y, z])))
    (dpos : 0 < d) (hD : d ≤ D) :
    burden (materialize ((a :: b :: c :: (mid ++ [x', y, z])).map (·-1))) d ≤
      (b :: c :: (mid ++ [x', y])).count d + (adjSums (b :: c :: (mid ++ [x', y]))).count d +
      (if a ≤ d then 1 else 0) + (if a+b ≤ d then 1 else 0) +
      (if z ≤ d then 1 else 0) + (if y+z ≤ d then 1 else 0) := by
  have gsEq : a :: b :: c :: (mid ++ [x', y, z]) = a :: ((b :: c :: (mid ++ [x', y])) ++ [z]) := by
    simp
  rw [gsEq] at pos tri ⊢
  generalize hδ : b :: c :: (mid ++ [x', y]) = δ at *
  have pos1 : ∀ g ∈ a :: (δ ++ [z]), 1 ≤ g := fun g hg => Nat.le_trans (by decide) (pos g hg)
  have ha := pos a (by simp)
  have hz := pos z (by simp)
  let w := materialize ((a :: (δ ++ [z])).map (·-1))
  have stats := materialStats ((a :: (δ ++ [z])).map (·-1)) (by simp) (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨g, hg, rfl⟩ := hx
    have := pos g hg; omega)
  have psum := pred_sum _ pos1
  simp only [List.length_map] at stats
  have sumEq : (a :: (δ ++ [z])).sum = a + δ.sum + z := by simp [List.sum_append]; omega
  have lenW : w.length + 1 = a + δ.sum + z := by
    have := stats.2.1; simp only [w] at *; omega
  have ne : w ≠ [] := by
    intro e; have := stats.2.2.1; simp [w] at e; simp [e] at this
  have cert := word_eq_certificate w ne
  have inside : ∀ x ∈ holes w, x < w.length - 1 + 1 := by
    intro x hx; have := holes_lt w x hx; omega
  have sb := sparseBurden_eq (w.length-1) d (holes w) (holes_nodup w) inside
  rw [← cert] at sb
  change burden w d ≤ _
  rw [sb]
  -- the hole coordinates
  have H : holes w = fromDiffs (a-1) δ := by
    have hp := holePositions ((a :: (δ ++ [z])).map (·-1)) 0
    simp only [Nat.zero_add, List.map_id'] at hp
    change holes w = _ at hp
    rw [hp, List.map_cons, positions_fromDiffs 0 (a-1) _ (by simp), Nat.zero_add, List.map_append]
    simp only [List.map_cons, List.map_nil, List.dropLast_concat]
    rw [pred_succ_map δ (fun g hg => pos1 g (by simp [hg]))]
  rw [H]
  unfold sparseBurden
  have triδ : triSpaced D δ := tri_dropLast δ z (tri_tail tri)
  have p1 := pairsBound D d (a-1) δ dpos hD triδ
  -- left end
  subst hδ
  have left := leftBound (a-1) b c d (mid ++ [x', y]) (by have := tri.1; omega)
  -- right end
  have right := rightEq (a-1) (w.length-1+1) d (b :: c :: (mid ++ [x', y])) (by
    simp only [List.sum_cons] at lenW ⊢; omega)
  have zEq : w.length - 1 + 1 - (a-1) - (b :: c :: (mid ++ [x', y])).sum = z := by omega
  rw [zEq] at right
  have revEq : (b :: c :: (mid ++ [x', y])).reverse = y :: x' :: (mid.reverse ++ [c, b]) := by simp
  rw [revEq] at right
  have far : d < z + y + x' := by
    have t3 := tri_last3 (a :: b :: c :: mid) x' y z (by simpa using tri)
    omega
  have rb := leftBoundLe z y x' d (mid.reverse ++ [c, b]) far
  rw [right]
  have l1 : (if a-1 < d then 1 else 0) = (if a ≤ d then 1 else 0) := by
    by_cases h : a ≤ d <;> simp [h] <;> omega
  have l2 : (if a-1+b < d then 1 else 0) = (if a+b ≤ d then 1 else 0) := by
    by_cases h : a+b ≤ d <;> simp [h] <;> omega
  rw [l1, l2] at left
  have r2 : (if z+y ≤ d then 1 else 0) = (if y+z ≤ d then 1 else 0) := by
    rw [Nat.add_comm]
  rw [r2] at rb
  omega

/-! ## Windows along the literal rows -/

/-- Adjacent sums, starting from a given predecessor. -/
def adj : Nat → List Nat → List Nat
  | _, [] => []
  | p, x::xs => (p+x) :: adj x xs

def lastOr : Nat → List Nat → Nat
  | p, [] => p
  | _, x::xs => lastOr x xs

theorem adj_append (p : Nat) (xs ys : List Nat) :
    adj p (xs ++ ys) = adj p xs ++ adj (lastOr p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [adj, lastOr, ih]

theorem lastOr_append (p : Nat) (xs ys : List Nat) :
    lastOr p (xs ++ ys) = lastOr (lastOr p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [lastOr, ih]

theorem adjSums_cons (x : Nat) (xs : List Nat) : adjSums (x :: xs) = adj x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [adjSums, adj, ih]

/-- Every window of three consecutive entries, including two predecessors, exceeds `T`. -/
def tri3 (T : Nat) : Nat → Nat → List Nat → Prop
  | _, _, [] => True
  | p, q, x::xs => T < p+q+x ∧ tri3 T q x xs

def last2 : Nat → Nat → List Nat → Nat × Nat
  | p, q, [] => (p, q)
  | _, q, x::xs => last2 q x xs

theorem tri3_append (T p q : Nat) (xs ys : List Nat) :
    tri3 T p q (xs ++ ys) ↔ tri3 T p q xs ∧ tri3 T (last2 p q xs).1 (last2 p q xs).2 ys := by
  induction xs generalizing p q with
  | nil => simp [tri3, last2]
  | cons x xs ih => simp [tri3, last2, ih, and_assoc]

theorem last2_append (p q : Nat) (xs ys : List Nat) :
    last2 p q (xs ++ ys) = last2 (last2 p q xs).1 (last2 p q xs).2 ys := by
  induction xs generalizing p q with
  | nil => rfl
  | cons x xs ih => simp [last2, ih]

theorem last2_free (p q p' q' : Nat) (l : List Nat) (h : 2 ≤ l.length) :
    last2 p q l = last2 p' q' l := by
  match l, h with
  | [x, y], _ => rfl
  | x::y::z::r, _ =>
    simp only [last2]

theorem tri3_triSpaced (T p q : Nat) (l : List Nat) (h : tri3 T p q l) : triSpaced T l := by
  match l, h with
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | x::y::z::r, h =>
    refine ⟨h.2.2.1, ?_⟩
    exact tri3_triSpaced T q x (y::z::r) h.2

/-- A cyclically spaced word stays spaced after any rotation. -/
theorem rotateTri (T : Nat) (xs ys : List Nat) (long : 2 ≤ (xs++ys).length)
    (closed : tri3 T (last2 0 0 (xs++ys)).1 (last2 0 0 (xs++ys)).2 (xs ++ ys)) :
    triSpaced T (ys ++ xs) := by
  let s := last2 0 0 (xs++ys)
  obtain ⟨hx, hy⟩ := (tri3_append ..).mp closed
  let s1 := last2 s.1 s.2 xs
  have back : last2 s1.1 s1.2 ys = s := by
    have := last2_append s.1 s.2 xs ys
    rw [← this]; exact last2_free _ _ _ _ _ long
  apply tri3_triSpaced T s1.1 s1.2
  apply (tri3_append ..).mpr
  exact ⟨hy, by rw [back]; exact hx⟩


/-! ## Blocks and rows -/

theorem blocks_lastOr (p c G s n : Nat) : lastOr p (blocks c G s (n+1)) = c+(n+1) := by
  rw [blocks, lastOr_append]; simp [lastOr]

theorem blocks_last2 (p q c G s n : Nat) : last2 p q (blocks c G s (n+1)) = (G, c+(n+1)) := by
  rw [blocks, last2_append]; simp [last2]

theorem blocks_length (c G s n : Nat) : (blocks c G s n).length = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [blocks, ih]; omega

/-- Closed form for adjacent sums along a run of blocks, with predecessor `p`. -/
theorem blockAdj (p c G s n x : Nat) (ok : n ≤ s) :
    (adj p (blocks c G s n)).count x =
      (if 1 ≤ n ∧ p+G = x then 1 else 0) +
      (if G+s-n ≤ x ∧ x+1 ≤ G+s then 2 else 0) +
      (if G+c+1 ≤ x ∧ x ≤ G+c+n then 1 else 0) +
      (if G+c+1 ≤ x ∧ x+1 ≤ G+c+n then 1 else 0) := by
  induction n with
  | zero => simp only [blocks, adj, List.count_nil]; (repeat' split) <;> omega
  | succ n ih =>
    rw [blocks, adj_append, List.count_append, ih (by omega)]
    cases n with
    | zero => simp [blocks, lastOr, adj, List.count_cons]; grind
    | succ m =>
      rw [blocks_lastOr]
      simp only [adj, List.count_cons, List.count_nil, beq_iff_eq]
      grind

theorem blockTri (T p q c G s n : Nat) (ok : n ≤ s) (one : 1 ≤ n)
    (h1 : T < p+q+G) (h2 : T < q+G+(s-1)) (h3 : T < 2*G+s-n) (h4 : T < c+G+s-1)
    (h5 : T < 2*G+c+1) : tri3 T p q (blocks c G s n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blocks, tri3_append]
    cases n with
    | zero => simp [blocks, last2, tri3]; omega
    | succ m =>
      refine ⟨ih (by omega) (by omega) (by omega), ?_⟩
      rw [blocks_last2]
      simp [tri3]; omega


theorem oddAdj (c a q x : Nat) (ok : a ≤ c) :
    (adj q (oddRows c a)).count x ≤ (if q+c = x then 1 else 0) + 2*a := by
  induction a generalizing q with
  | zero => simp [oddRows, adj, List.count_cons]
  | succ a ih =>
    have r := ih (c+(a+1)) (by omega)
    have bl := blockAdj c c (c+(a+1)) c (a+1) x (by omega)
    have e : (adj q (oddRows c (a+1))).count x = (if q+c = x then 1 else 0) +
        (adj c (blocks c (c+(a+1)) c (a+1))).count x + (adj (c+(a+1)) (oddRows c a)).count x := by
      simp only [oddRows, adj_append, List.count_append, lastOr_append]
      rw [blocks_lastOr]
      simp [adj, lastOr, List.count_cons]
    rw [e, bl]
    generalize (adj (c+(a+1)) (oddRows c a)).count x = R at r
    revert r; (repeat' split) <;> omega

theorem evenAdj (c a q x : Nat) (ok : a ≤ c) :
    (adj q (evenRows c a)).count x ≤ (if q+(c+a) = x then 1 else 0) +
      (if x+1 ≤ 2*c+2*a then 2*a else 0) := by
  induction a generalizing q with
  | zero => simp [evenRows, adj]
  | succ a ih =>
    have r := ih (c+(a+1)) (by omega)
    cases a with
    | zero =>
      have e : (adj q (evenRows c 1)).count x =
          (if q+(c+1) = x then 1 else 0) + 2*(if c+1+c = x then 1 else 0) := by
        simp only [evenRows, blocks, adj, List.count_cons, List.count_nil, beq_iff_eq,
          List.nil_append, List.cons_append, List.singleton_append, List.append_nil]
        have : c+1-(0+1) = c := by omega
        rw [this]; (repeat' split) <;> omega
      rw [e]; (repeat' split) <;> omega
    | succ m =>
      have bl := blockAdj q c (c+(m+1+1)) (c+1) (m+1) x (by omega)
      have e : (adj q (evenRows c (m+1+1))).count x =
          (adj q (blocks c (c+(m+1+1)) (c+1) (m+1))).count x +
          ((if c+(m+1)+(c+(m+1+1)) = x then 1 else 0) +
           2*(if c+(m+1+1)+(c-(m+1)) = x then 1 else 0)) +
          (adj (c+(m+1+1)) (evenRows c (m+1))).count x := by
        rw [evenRows, adj_append, adj_append, List.count_append, List.count_append,
          lastOr_append, blocks_lastOr]
        have : c+1-(m+1+1) = c-(m+1) := by omega
        simp only [this, adj, lastOr, List.count_cons, List.count_nil, beq_iff_eq]
        (repeat' split) <;> omega
      rw [e, bl]
      generalize (adj (c+(m+1+1)) (evenRows c (m+1))).count x = R at r
      revert r; (repeat' split) <;> omega

theorem oddTri (T c a p q : Nat) (ok : a ≤ c) (hT : T+3 ≤ 3*c)
    (hp : T < p+q+c) (hq : T < q+2*c) : tri3 T p q (oddRows c a) := by
  induction a generalizing p q with
  | zero => simp [oddRows, tri3]; omega
  | succ a ih =>
    simp only [oddRows]
    rw [tri3_append, tri3_append, last2_append]
    refine ⟨⟨by simp [tri3]; omega, ?_⟩, ?_⟩
    · simp only [last2]
      exact blockTri T q c c (c+(a+1)) c (a+1) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [last2]
      rw [blocks_last2]
      exact ih _ _ (by omega) (by omega) (by omega)

theorem evenTri (T c a p q : Nat) (ok : a ≤ c) (one : 1 ≤ a) (hT : T+3 ≤ 3*c)
    (hp : T < p+q+(c+a)) (hq : T < q+(c+a)+c) : tri3 T p q (evenRows c a) := by
  induction a generalizing p q with
  | zero => omega
  | succ a ih =>
    simp only [evenRows]
    rw [tri3_append, tri3_append, last2_append]
    cases a with
    | zero => simp [blocks, evenRows, tri3, last2]; omega
    | succ m =>
      refine ⟨⟨blockTri T p q c (c+(m+1+1)) (c+1) (m+1) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩, ?_⟩
      · rw [blocks_last2]; simp [tri3]; omega
      · rw [blocks_last2]; simp only [last2]
        exact ih _ _ (by omega) (by omega) (by omega) (by omega)


/-! ## The cut word -/

def rowsOf (even : Bool) (h : Nat) : List Nat :=
  if even then evenRows (h+1) h else oddRows (h+1) (h-1)

theorem prefix_eq (even : Bool) (h t : Nat) :
    prefixWord even h t = rowsOf even h ++ List.replicate t (cutoff even h) := rfl

theorem last2_snd (p q : Nat) (l : List Nat) : (last2 p q l).2 = lastOr q l := by
  induction l generalizing p q with
  | nil => rfl
  | cons x l ih => simp [last2, lastOr, ih]

theorem lastOr_rep (p k t : Nat) (l : List Nat) (ht : 0 < t) :
    lastOr p (l ++ List.replicate t k) = k := by
  rw [lastOr_append]
  obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
  generalize lastOr p l = r
  induction s generalizing r with
  | zero => rfl
  | succ s ih => rw [List.replicate_succ, lastOr]; exact ih (by omega) k

theorem oddLastOr (p c a : Nat) : lastOr p (oddRows c a) = c := by
  induction a generalizing p with
  | zero => rfl
  | succ a ih => simp only [oddRows, lastOr_append]; exact ih _

theorem evenLastOr (p c a : Nat) : lastOr p (evenRows c (a+1)) = c+1 := by
  induction a generalizing p with
  | zero => simp [evenRows, blocks, lastOr]
  | succ a ih => rw [evenRows, lastOr_append]; exact ih _

theorem repTri (T p q k t : Nat) (h1 : T < q+k) (h2 : T < k+k) :
    tri3 T p q (List.replicate t k) := by
  induction t generalizing p q with
  | zero => trivial
  | succ t ih =>
    rw [List.replicate_succ]
    exact ⟨by omega, ih _ _ (by omega)⟩

theorem rowsLast (even : Bool) (h p : Nat) (hh : 2 ≤ h) : h+1 ≤ lastOr p (rowsOf even h) := by
  cases even
  · simp [rowsOf, oddLastOr]
  · obtain ⟨a, rfl⟩ : ∃ a, h = a+1 := ⟨h-1, by omega⟩
    simp [rowsOf, evenLastOr]

theorem wordTri (even : Bool) (h t p q : Nat) (hh : 2 ≤ h) (ht : 0 < t)
    (hpq : 2*h ≤ p+q) (hq : h ≤ q) :
    tri3 (3*h) p q (prefixWord even h t) := by
  rw [prefix_eq, tri3_append]
  have hk : 2*h+1 ≤ cutoff even h := by unfold cutoff; split <;> omega
  constructor
  · cases even
    · simp only [rowsOf, Bool.false_eq_true, ite_false]
      exact oddTri (3*h) (h+1) (h-1) p q (by omega) (by omega) (by omega) (by omega)
    · simp only [rowsOf, ite_true]
      exact evenTri (3*h) (h+1) h p q (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [last2_snd]
    have := rowsLast even h q hh
    exact repTri _ _ _ _ _ (by omega) (by omega)

theorem cutTri (even : Bool) (h t : Nat) (hh : 2 ≤ h) (ht : 0 < t) :
    triSpaced (3*h) (cutWord even h t) := by
  unfold cutWord
  simp only
  generalize hi : (if 2 ≤ t then (prefixWord even h t).length - 1 else
    if even = true then 0 else 2 * (cutoff even h - 3)) = i
  have hk : 2*h+1 ≤ cutoff even h := by unfold cutoff; split <;> omega
  have long : 2 ≤ (prefixWord even h t).length := by
    rw [prefix_eq, List.length_append]
    have : 2 ≤ (rowsOf even h).length := by
      cases even
      · obtain ⟨a, e⟩ : ∃ a, h-1 = a+1 := ⟨h-2, by omega⟩
        simp [rowsOf, e, oddRows, blocks_length]; omega
      · obtain ⟨a, rfl⟩ : ∃ a, h = a+1 := ⟨h-1, by omega⟩
        cases a with
        | zero => omega
        | succ a => simp [rowsOf, evenRows, blocks_length]; omega
    omega
  apply rotateTri (3*h) ((prefixWord even h t).take i) ((prefixWord even h t).drop i)
    (by rw [List.take_append_drop]; exact long)
  rw [List.take_append_drop]
  have snd : (last2 0 0 (prefixWord even h t)).2 = cutoff even h := by
    rw [last2_snd, prefix_eq, lastOr_rep _ _ _ _ ht]
  apply wordTri even h t _ _ hh ht <;> omega


theorem adj_count_le_adjSums (q : Nat) (l : List Nat) (x : Nat) :
    (adjSums l).count x ≤ (adj q l).count x := by
  cases l with
  | nil => simp [adjSums, adj]
  | cons y l => rw [adjSums_cons]; simp only [adj, List.count_cons]; omega

/-- Rotating a word adds at most the one adjacent pair across the old ends. -/
theorem rotAdj (xs ys : List Nat) (y0 : Nat) (ys' : List Nat) (hy : ys = y0 :: ys') (x : Nat) :
    (adjSums (ys ++ xs)).count x ≤ (adjSums (xs ++ ys)).count x +
      (match xs with | [] => 0 | x0 :: _ => if lastOr y0 ys' + x0 = x then 1 else 0) := by
  subst hy
  cases xs with
  | nil => simp
  | cons x0 xs' =>
    simp only [List.cons_append, adjSums_cons, adj_append, adj, List.count_append,
      List.count_cons, beq_iff_eq]
    omega

theorem repAdj (p k t x : Nat) (hx : x < p+k) (hk : x < k+k) :
    (adj p (List.replicate t k)).count x = 0 := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, adj, List.count_cons, ih k hk]
    simp; omega

theorem rowsAdj (even : Bool) (h x : Nat) (hh : 2 ≤ h) (hx : x ≤ 3*h) :
    (adjSums (rowsOf even h)).count x ≤ 2*h - (if even then 0 else 2) := by
  have := adj_count_le_adjSums (3*h+1) (rowsOf even h) x
  cases even
  · have r := oddAdj (h+1) (h-1) (3*h+1) x (by omega)
    simp only [rowsOf, Bool.false_eq_true, ite_false] at this ⊢
    have : (if 3*h+1+(h+1) = x then 1 else 0) = 0 := by simp; omega
    omega
  · have r := evenAdj (h+1) h (3*h+1) x (by omega)
    simp only [rowsOf, ite_true] at this ⊢
    have e : (if 3*h+1+(h+1+h) = x then 1 else 0) = 0 := by simp; omega
    rw [e] at r
    have : (if x+1 ≤ 2*(h+1)+2*h then 2*h else 0) ≤ 2*h := by split <;> omega
    omega

theorem blocks_head (c G s n : Nat) :
    ∃ rest, blocks c G s (n+1) = G :: (s-1) :: G :: (c+1) :: rest := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨rest, e⟩ := ih
    exact ⟨rest ++ [G, s-(n+1+1), G, c+(n+1+1)], by rw [blocks, e]; simp⟩

/-- The row part starts with `h+1` (odd cutoff) or `2h+1` then `h+1` (even cutoff). -/
theorem rowsHead2 (even : Bool) (h : Nat) (hh : 2 ≤ h) :
    ∃ R', rowsOf even h = (if even then 2*h+1 else h+1) ::
      (if even then h+1 else 2*h) :: R' := by
  cases even
  · obtain ⟨a, e⟩ : ∃ a, h-1 = a+1 := ⟨h-2, by omega⟩
    obtain ⟨rest, eb⟩ := blocks_head (h+1) (h+1+(a+1)) (h+1) a
    refine ⟨h :: 2*h :: (h+2) :: (rest ++ oddRows (h+1) a), ?_⟩
    simp only [rowsOf, e, oddRows, eb, Bool.false_eq_true, ite_false]
    have : h+1+(a+1) = 2*h := by omega
    simp [this]
  · obtain ⟨a, rfl⟩ : ∃ a, h = a+1 := ⟨h-1, by omega⟩
    cases a with
    | zero => omega
    | succ a =>
      obtain ⟨rest, eb⟩ := blocks_head (a+1+1+1) (a+1+1+1+(a+1+1)) (a+1+1+1+1) a
      refine ⟨(2*(a+1+1)+1) :: (a+1+1+1+1) :: (rest ++ [a+1+1+1+(a+1+1), a+1+1+1+1-(a+1+1),
        a+1+1+1+(a+1+1)] ++ evenRows (a+1+1+1) (a+1)), ?_⟩
      simp only [rowsOf, evenRows, eb, ite_true]
      have : a+1+1+1+(a+1+1) = 2*(a+1+1)+1 := by omega
      simp [this]

theorem rowsHead (even : Bool) (h : Nat) (hh : 2 ≤ h) :
    ∃ r0 R', rowsOf even h = r0 :: R' ∧ h+1 ≤ r0 := by
  obtain ⟨R', e⟩ := rowsHead2 even h hh
  exact ⟨_, _, e, by split <;> omega⟩

/-- Adjacent pairs of the cut word at distances up to 3h. -/
theorem cutAdj (even : Bool) (h t x : Nat) (hh : 2 ≤ h) (ht : 0 < t) (hx : x ≤ 3*h) :
    (adjSums (cutWord even h t)).count x ≤ 2*h - (if even then 0 else 2) := by
  have hk : 2*h+1 ≤ cutoff even h := by unfold cutoff; split <;> omega
  obtain ⟨r0, R', hR, hr0⟩ := rowsHead even h hh
  have word : (adjSums (prefixWord even h t)).count x = (adjSums (rowsOf even h)).count x := by
    rw [prefix_eq, hR, List.cons_append, adjSums_cons, adjSums_cons, adj_append,
      List.count_append]
    have lst : h+1 ≤ lastOr r0 R' := by
      have := rowsLast even h 0 hh; rw [hR] at this; simpa [lastOr] using this
    rw [repAdj _ _ _ _ (by omega) (by omega)]; rfl
  unfold cutWord; simp only
  generalize (if 2 ≤ t then (prefixWord even h t).length - 1 else
    if even = true then 0 else 2 * (cutoff even h - 3)) = i
  have bound := rowsAdj even h x hh hx
  generalize hw : prefixWord even h t = w at word
  have lastK : lastOr 0 w = cutoff even h := by rw [← hw, prefix_eq, lastOr_rep _ _ _ _ ht]
  have headW : w.head? = some r0 := by rw [← hw, prefix_eq, hR]; rfl
  cases hd : w.drop i with
  | nil =>
    have : w.take i = w := List.take_of_length_le (by
      have := congrArg List.length hd; simp at this; omega)
    rw [this, List.nil_append]; omega
  | cons y0 ys' =>
    have r := rotAdj (w.take i) (w.drop i) y0 ys' hd x
    rw [List.take_append_drop, hd] at r
    have seam : (match w.take i with | [] => 0 | x0 :: _ => if lastOr y0 ys' + x0 = x then 1 else 0) = 0 := by
      cases ht' : w.take i with
      | nil => rfl
      | cons x0 rest =>
        have hl : lastOr y0 ys' = cutoff even h := by
          rw [← lastK, ← List.take_append_drop i w, hd, lastOr_append]; rfl
        have hx0 : x0 = r0 := by
          have := congrArg List.head? ht'
          rw [List.head?_take] at this
          split at this
          · simp at this
          · rw [headW] at this; simp at this; exact this.symm
        simp only [hl, hx0]; split <;> omega
    rw [seam] at r
    omega

theorem cutPos (even : Bool) (h t : Nat) (hh : 1 ≤ h) :
    ∀ g ∈ cutWord even h t, 2 ≤ g ∧ g ≤ cutoff even h := by
  intro g hg
  have c := List.count_pos_iff.mpr hg
  rw [cutInventory _ _ _ _ hh] at c
  have k : 2 ≤ cutoff even h := by unfold cutoff; split <;> omega
  split at c <;> split at c <;> omega

theorem spaced_adjSums (T p : Nat) (l : List Nat) (h : spacedFrom T p l) :
    ∀ s ∈ adjSums l, T ≤ s := by
  match l, h with
  | [], _ => simp [adjSums]
  | [_], _ => simp [adjSums]
  | x::y::r, h =>
    intro s hs
    simp only [adjSums, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h.2.1
    · exact spaced_adjSums T x (y::r) h.2 s hs

theorem adjSums_last2 (l : List Nat) (y z : Nat) : y+z ∈ adjSums (l ++ [y, z]) := by
  induction l with
  | nil => simp [adjSums]
  | cons a l ih =>
    cases l with
    | nil => simp [adjSums]
    | cons b l => simp only [List.cons_append, adjSums, List.mem_cons] at ih ⊢; exact Or.inr ih

theorem lastOr_snoc (p y : Nat) (M : List Nat) : lastOr p (M ++ [y]) = y := by
  rw [lastOr_append]; rfl

theorem shortArith (e h K t d a b y z B C A A' : Nat) (he : e ≤ 1) (hk : K = 2*h+1+e) (hh : 16 ≤ h)
    (ht0 : 0 < t) (htk : t < K) (dpos : 0 < d) (hd : d ≤ 3*h)
    (G : B ≤ C + A + (if a ≤ d then 1 else 0) + (if a+b ≤ d then 1 else 0) +
       (if z ≤ d then 1 else 0) + (if y+z ≤ d then 1 else 0))
    (cnt : (if 2 ≤ d ∧ d < K then d-1 else 0) + (if d = K then t else 0) =
       (if a = d then 1 else 0) + C + (if z = d then 1 else 0))
    (adjLe : A ≤ A') (adjB : A' ≤ 2*h - (if e = 1 then 0 else 2))
    (adjZero : d ≤ K → A' = 0) (yz : K+1 ≤ y+z) (az : a ≤ K) (zz : z ≤ K)
    (ha : K - 1 ≤ a) (hz : K - 1 ≤ z) (hab : 3*h < a+b)
    (h2 : 2 ≤ t → a = K ∧ z = K) (hyz : e = 1 → 3*h < y+z) : B < d := by
  have i1 : (if a+b ≤ d then 1 else 0) = 0 := by simp; omega
  rw [i1] at G
  by_cases dk : d ≤ K
  · have := adjZero dk
    have i2 : (if y+z ≤ d then 1 else 0) = 0 := by simp; omega
    rw [i2] at G
    by_cases dK : d = K
    · subst dK
      by_cases t2 : 2 ≤ t
      · obtain ⟨rfl, rfl⟩ := h2 t2
        simp at cnt G; omega
      · revert cnt G; (repeat' split) <;> omega
    · revert cnt G; (repeat' split) <;> omega
  · have i3 : (if 2 ≤ d ∧ d < K then d-1 else 0) + (if d = K then t else 0) = 0 := by
      simp; omega
    rw [i3] at cnt
    by_cases ee : e = 1
    · have := hyz ee
      have i2 : (if y+z ≤ d then 1 else 0) = 0 := by simp; omega
      rw [i2] at G; simp [ee] at adjB; revert cnt G; (repeat' split) <;> omega
    · simp [ee] at adjB; revert cnt G; (repeat' split) <;> omega

theorem adjSums_inner (a z d : Nat) (l : List Nat) :
    (adjSums l).count d ≤ (adjSums (a :: (l ++ [z]))).count d := by
  rw [adjSums_cons, adj_append, List.count_append]
  have := adj_count_le_adjSums a l d
  omega

/-- Final arithmetic: a cut word of the right shape satisfies the short bound. -/
theorem shortFromShape (even : Bool) (h t d a b y z : Nat) (M : List Nat)
    (hh : 16 ≤ h) (ht0 : 0 < t) (htk : t < cutoff even h) (dpos : 0 < d) (hd : d ≤ 3*h)
    (shape : cutWord even h t = a :: b :: (M ++ [y, z])) (hM : 2 ≤ M.length)
    (ha : cutoff even h - 1 ≤ a) (hz : cutoff even h - 1 ≤ z) (hab : 3*h < a+b)
    (h2 : 2 ≤ t → a = cutoff even h ∧ z = cutoff even h)
    (hyz : even = true → 3*h < y+z) :
    burden (witnessWord even h t) d < d := by
  obtain ⟨c', M', rfl⟩ : ∃ c' M', M = c' :: M' := by
    cases M with
    | nil => simp at hM
    | cons c' M' => exact ⟨c', M', rfl⟩
  have ne : M' ≠ [] := by intro e; subst e; simp at hM
  obtain ⟨mid, x', rfl⟩ : ∃ mid x', M' = mid ++ [x'] :=
    ⟨M'.dropLast, M'.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
  have shape' : cutWord even h t = a :: b :: c' :: (mid ++ [x', y, z]) := by
    rw [shape]; simp
  have pos := cutPos even h t (by omega)
  have tri := cutTri even h t (by omega) ht0
  rw [shape'] at pos tri
  have G := shortGeneric (3*h) d a b c' x' y z mid (fun g hg => (pos g hg).1) tri dpos hd
  have wEq : witnessWord even h t = materialize ((a :: b :: c' :: (mid ++ [x', y, z])).map (·-1)) := by
    unfold witnessWord runLengths; rw [shape']
  rw [wEq]
  -- counts of single gaps
  have inv := cutInventory even h t d (by omega)
  have split : cutWord even h t = a :: ((b :: c' :: (mid ++ [x', y])) ++ [z]) := by
    rw [shape']; simp
  have cnt : (cutWord even h t).count d = (if a = d then 1 else 0) +
      (b :: c' :: (mid ++ [x', y])).count d + (if z = d then 1 else 0) := by
    rw [split, List.count_cons, List.count_append]; simp [List.count_cons]; omega
  -- adjacent pairs
  have adjLe : (adjSums (b :: c' :: (mid ++ [x', y]))).count d ≤ (adjSums (cutWord even h t)).count d := by
    rw [split]; exact adjSums_inner _ _ _ _
  have adjB := cutAdj even h t d (by omega) ht0 hd
  have sp := spaced_adjSums _ _ _ (cutSpacing even h t (by omega) ht0)
  have adjZero : d ≤ cutoff even h → (adjSums (cutWord even h t)).count d = 0 := by
    intro hdk
    apply List.count_eq_zero.mpr
    intro m; have := sp d m; omega
  have yz : cutoff even h + 1 ≤ y + z := by
    apply sp; rw [shape]; simpa using adjSums_last2 (a :: b :: c' :: mid ++ [x']) y z
  have az := (pos a (by simp)).2
  have zz := (pos z (by simp)).2
  rw [cnt] at inv
  have he : (if even then 1 else 0) ≤ 1 := by split <;> omega
  have adjB' : (adjSums (cutWord even h t)).count d ≤
      2*h - (if (if even then 1 else 0) = 1 then 0 else 2) := by cases even <;> simpa using adjB
  exact shortArith (if even then 1 else 0) h (cutoff even h) t d a b y z _ _ _ _ he rfl hh ht0 htk
    dpos hd G inv.symm adjLe adjB' adjZero yz az zz ha hz hab h2
    (fun e => hyz (by cases even <;> simp_all))


theorem rowsLong (even : Bool) (h : Nat) (hh : 3 ≤ h) : 6 ≤ (rowsOf even h).length := by
  cases even
  · obtain ⟨a, e⟩ : ∃ a, h-1 = a+1 := ⟨h-2, by omega⟩
    simp [rowsOf, e, oddRows, blocks_length]; omega
  · obtain ⟨a, rfl⟩ : ∃ a, h = a+1+1 := ⟨h-2, by omega⟩
    simp [rowsOf, evenRows, blocks_length]; omega

theorem lastOr_free (p q : Nat) (l : List Nat) (ne : l ≠ []) : lastOr p l = lastOr q l := by
  cases l with
  | nil => contradiction
  | cons a l => rfl

/-- Split off the last entry of a nonempty list, naming it by `lastOr`. -/
theorem snocForm (p : Nat) (l : List Nat) (ne : l ≠ []) :
    ∃ M, l = M ++ [lastOr p l] ∧ M.length + 1 = l.length := by
  refine ⟨l.dropLast, ?_, by cases l with | nil => contradiction | cons a l => simp⟩
  conv => lhs; rw [← List.dropLast_concat_getLast ne]
  congr 2
  conv => rhs; rw [← List.dropLast_concat_getLast ne]
  rw [lastOr_snoc]

theorem shapeT2 (even : Bool) (h t : Nat) (hh : 16 ≤ h) (ht : 2 ≤ t) :
    ∃ b y M, cutWord even h t = cutoff even h :: b :: (M ++ [y, cutoff even h]) ∧
      2 ≤ M.length ∧ h+1 ≤ b ∧ h+1 ≤ y := by
  obtain ⟨r0, R1, hR, hr0⟩ := rowsHead even h (by omega)
  have long := rowsLong even h (by omega)
  have hk : 2*h+1 ≤ cutoff even h := by unfold cutoff; split <;> omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s+2 := ⟨t-2, by omega⟩
  have word : prefixWord even h (s+2) = (rowsOf even h ++ List.replicate (s+1) (cutoff even h)) ++
      [cutoff even h] := by
    rw [prefix_eq, List.replicate_succ' (n := s+1), List.append_assoc]
  have cw : cutWord even h (s+2) = cutoff even h :: (r0 :: (R1 ++ List.replicate (s+1) (cutoff even h))) := by
    unfold cutWord
    simp only [show 2 ≤ s+2 by omega, ite_true]
    rw [word]
    have len : (rowsOf even h ++ List.replicate (s+1) (cutoff even h)).length =
        ((rowsOf even h ++ List.replicate (s+1) (cutoff even h)) ++ [cutoff even h]).length - 1 := by
      simp
    rw [List.drop_left' len, List.take_left' len, hR]; rfl
  cases s with
  | zero =>
    have ne : R1 ≠ [] := by intro e; rw [hR, e] at long; simp at long
    obtain ⟨M, hM, hlen⟩ := snocForm r0 R1 ne
    have lst := rowsLast even h 0 (by omega)
    rw [hR] at lst; simp only [lastOr] at lst
    refine ⟨r0, lastOr r0 R1, M, ?_, ?_, hr0, lst⟩
    · rw [cw]; conv => lhs; rw [hM]
      simp
    · rw [hR] at long; simp at long; omega
  | succ s =>
    refine ⟨r0, cutoff even h, R1 ++ List.replicate s (cutoff even h), ?_, ?_, hr0, by omega⟩
    · rw [cw, List.replicate_succ', List.replicate_succ']; simp
    · rw [hR] at long; simp at long; simp; omega

theorem shapeEven1 (h : Nat) (hh : 16 ≤ h) :
    ∃ M, cutWord true h 1 = (2*h+1) :: (h+1) :: (M ++ [h+2, cutoff true h]) ∧ 2 ≤ M.length := by
  obtain ⟨R', hR⟩ := rowsHead2 true h (by omega)
  simp only [ite_true] at hR
  have long := rowsLong true h (by omega)
  have ne : R' ≠ [] := by intro e; rw [hR, e] at long; simp at long
  obtain ⟨M, hM, hlen⟩ := snocForm 0 R' ne
  have lst : lastOr 0 R' = h+2 := by
    have := evenLastOr 0 (h+1) (h-1)
    rw [show h-1+1 = h by omega] at this
    have e2 : lastOr 0 (rowsOf true h) = lastOr 0 R' := by
      rw [hR]; simp only [lastOr]; exact lastOr_free _ _ _ ne
    rw [← e2]; simpa [rowsOf] using this
  refine ⟨M, ?_, ?_⟩
  · unfold cutWord
    simp only [show ¬ (2 ≤ 1) by omega, ite_false, ite_true, List.drop_zero, List.take_zero,
      List.append_nil]
    rw [prefix_eq, hR]; conv => lhs; rw [hM]
    simp [lst]
  · rw [hR] at long; simp at long; omega


theorem oddHead (c a : Nat) : ∃ T, oddRows c a = c :: T := by
  cases a with
  | zero => exact ⟨[], rfl⟩
  | succ a => exact ⟨blocks c (c + (a + 1)) c (a + 1) ++ oddRows c a, by simp [oddRows]⟩

theorem shapeOdd1 (h : Nat) (hh : 16 ≤ h) :
    ∃ M, cutWord false h 1 = (2*h) :: (h+1) :: (M ++ [2, 2*h]) ∧ 2 ≤ M.length := by
  obtain ⟨a, ea⟩ : ∃ a, h-1 = a+1 := ⟨h-2, by omega⟩
  obtain ⟨T, hT⟩ := oddHead (h+1) a
  have hG : h+1+(a+1) = 2*h := by omega
  have hs : h+1-(a+1) = 2 := by omega
  have word : prefixWord false h 1 =
      ([h+1] ++ blocks (h+1) (2*h) (h+1) a ++ [2*h, 2, 2*h]) ++
        ((2*h) :: (oddRows (h+1) a ++ [cutoff false h])) := by
    rw [prefix_eq]
    simp only [rowsOf, Bool.false_eq_true, ite_false, ea, oddRows, blocks, hG, hs]
    simp
  have len : ([h+1] ++ blocks (h+1) (2*h) (h+1) a ++ [2*h, 2, 2*h]).length =
      2*(cutoff false h - 3) := by
    simp [blocks_length, cutoff]; omega
  refine ⟨T ++ [cutoff false h, h+1] ++ blocks (h+1) (2*h) (h+1) a ++ [2*h], ?_, by simp; omega⟩
  unfold cutWord
  simp only [show ¬ (2 ≤ 1) by omega, ite_false, Bool.false_eq_true]
  rw [word, List.drop_left' len, List.take_left' len, hT]
  simp

theorem shortBoundProof : ∀ (even : Bool) (h t d : Nat), 16 ≤ h → 0 < t → t < cutoff even h →
    0 < d → d ≤ 3*h → burden (witnessWord even h t) d < d := by
  intro even h t d hh ht0 htk dpos hd
  have hk : cutoff even h = 2*h+1+(if even then 1 else 0) := rfl
  by_cases t2 : 2 ≤ t
  · obtain ⟨b, y, M, shape, hM, hb, hy⟩ := shapeT2 even h t hh t2
    exact shortFromShape even h t d _ b y _ M hh ht0 htk dpos hd shape hM (by omega) (by omega)
      (by split at hk <;> omega) (fun _ => ⟨rfl, rfl⟩) (fun _ => by split at hk <;> omega)
  · obtain rfl : t = 1 := by omega
    cases even
    · obtain ⟨M, shape, hM⟩ := shapeOdd1 h hh
      exact shortFromShape false h 1 d _ _ _ _ M hh ht0 htk dpos hd shape hM
        (by simp [cutoff]) (by simp [cutoff]) (by omega) (by omega) (by simp)
    · obtain ⟨M, shape, hM⟩ := shapeEven1 h hh
      exact shortFromShape true h 1 d _ _ _ _ M hh ht0 htk dpos hd shape hM
        (by simp [cutoff]) (by simp [cutoff]) (by omega) (by omega)
        (fun _ => by simp [cutoff]; omega)

#print axioms shortBoundProof

end Golomb.AW
