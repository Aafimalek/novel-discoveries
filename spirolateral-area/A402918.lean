import Init

/-! Winding support of the right-angle spirolaterals of OEIS A402918.
A cell (x,y) is tested at (x+1/2,y+1/2). All boxes are half open. -/

namespace Spirolateral
set_option maxHeartbeats 1200000

inductive Dir where | E | N | W | S deriving DecidableEq
open Dir

structure State where
  a : Int
  b : Int
  dir : Dir
  score : Int

def hit (p : Prop) [Decidable p] : Int := if p then 1 else 0

def corner (x y a b : Int) := hit (x < a ∧ y < b)

def vert (x y a b c : Int) := corner x y a c - corner x y a b

theorem crossing (x y a b c : Int) :
    vert x y a b c = hit (x < a ∧ b ≤ y ∧ y < c) - hit (x < a ∧ c ≤ y ∧ y < b) := by
  unfold vert corner hit
  grind

def step (x y l : Int) (s : State) : State :=
  match s.dir with
  | E => ⟨s.a+l, s.b, N, s.score⟩
  | N => ⟨s.a, s.b+l, W, s.score + vert x y s.a s.b (s.b+l)⟩
  | W => ⟨s.a-l, s.b, S, s.score⟩
  | S => ⟨s.a, s.b-l, E, s.score + vert x y s.a s.b (s.b-l)⟩

def run (x y : Int) (s : State) : Nat → State
  | 0 => s
  | i+1 => step x y (i+1 : Nat) (run x y s i)

def walk (k : Nat) (x y : Int) : State :=
  let next := fun s => run x y s k
  let two := next (next ⟨0,0,E,0⟩)
  if k % 2 = 0 then two else next (next two)

def Box (l r b t x y : Int) : Prop := l ≤ x ∧ x < r ∧ b ≤ y ∧ y < t

def rect (l r b t x y : Int) :=
  vert x y r b t - vert x y l b t

theorem rect_hit {l r b t x y : Int} (h : l ≤ r) (g : b ≤ t) :
    rect l r b t x y = hit (l ≤ x ∧ x < r ∧ b ≤ y ∧ y < t) := by
  unfold rect vert corner hit
  grind

-- A completed group of four steps, compared to a two-segment return path.
def layer (m u v : Int) :=
  rect (-m) (m-1) (-m+2) m u v + rect (-m) 0 (-m) (-m+2) u v

def patch (m u v : Int) : Prop :=
  -m ≤ u ∧ u < m-1 ∧ -m ≤ v ∧ v < m ∧ (u < 0 ∨ -m+2 ≤ v)

def layers (u v : Int) : Nat → Int
  | 0 => 0
  | i+1 => layers u v i + layer (2*(i+1 : Int)) u v

theorem layers_spec (u v : Int) (i : Nat) :
    0 ≤ layers u v i ∧ (0 < layers u v i ↔ patch (2*i) u v) := by
  induction i with
  | zero => simp [layers, patch]; omega
  | succ i ih =>
    rw [layers, layer, rect_hit (by omega) (by omega), rect_hit (by omega) (by omega)]
    unfold hit
    unfold patch at *
    grind

-- Coordinates relative to the beginning of a run, in its initial frame.
def localCell (d : Dir) (u v : Int) : Int × Int :=
  match d with
  | E => (u,v)
  | N => (v,-u-1)
  | W => (-u-1,-v-1)
  | S => (-v-1,u)

def base (d : Dir) (a b m : Int) : Int × Int :=
  match d with
  | E => (a-m,b-m)
  | N => (a+m,b-m)
  | W => (a+m,b+m)
  | S => (a-m,b+m)

def elbow (d : Dir) (a _b m : Int) : Int :=
  match d with
  | E | W => a
  | N => a+m
  | S => a-m

def groupsEnd (x y a b w : Int) (d : Dir) (i : Nat) : State :=
  let uv := localCell d (x-a) (y-b)
  let p := base d a b (2*i)
  ⟨p.1, p.2, d, w + layers uv.1 uv.2 i + vert x y (elbow d a b (2*i)) b p.2⟩


def frame (d : Dir) (x y a b l r f g : Int) :=
  match d with
  | E => rect (a+l) (a+r) (b+f) (b+g) x y
  | N => rect (a-g) (a-f) (b+l) (b+r) x y
  | W => rect (a-r) (a-l) (b-g) (b-f) x y
  | S => rect (a+f) (a+g) (b-r) (b-l) x y

theorem frame_eq (d : Dir) (x y a b l r f g : Int) (hl : l ≤ r) (hf : f ≤ g) :
    rect l r f g (localCell d (x-a) (y-b)).1 (localCell d (x-a) (y-b)).2 =
    frame d x y a b l r f g := by
  cases d <;> simp only [frame, localCell] <;>
    rw [rect_hit hl hf, rect_hit (by omega) (by omega)] <;> unfold hit <;> grind

theorem groups (x y a b w : Int) (d : Dir) (i : Nat) :
    run x y ⟨a,b,d,w⟩ (4*i) = groupsEnd x y a b w d i := by
  induction i with
  | zero =>
    cases d <;> simp [run, groupsEnd, layers, base, vert]
  | succ i ih =>
    rw [show 4*(i+1) = 4*i+4 by omega, run, run, run, run, ih]
    simp only [groupsEnd, layers, layer]
    rw [frame_eq d x y a b _ _ _ _ (by omega) (by omega),
        frame_eq d x y a b _ _ _ _ (by omega) (by omega)]
    cases d <;> simp only [base, step, frame, rect, elbow, vert, State.mk.injEq] <;> grind



def extra (i : Nat) (u v : Int) :=
  let m : Int := 2*i
  layers u v i + rect 0 (m+1) (-m) 0 u v + rect (-m-2) (m+1) 0 (m+2) u v

def w1 (m x y : Int) (i : Nat) :=
  rect 0 (2*m+1) (-m) (m+1) x y +
  layers x y i + layers (y+m) (m-x) i + layers (2*m-x) (-y) i + layers (m-y) (x-m) i

def w2 (m x y : Int) (i : Nat) :=
  rect 0 (m+1) (-m) (2*m+2) x y + layers x y i + layers (m-x) (m+1-y) i

def w3 (d x y : Int) (i : Nat) :=
  extra i x y + extra i (d-1-y) (x+d) + extra i (-x-1) (2*d-1-y) +
  extra i (y-d) (d-x-1) - rect (-d) d 0 (2*d) x y

theorem walk1 (i : Nat) (x y : Int) :
    walk (4*i+1) x y = ⟨0,0,E,w1 (2*i) x y i⟩ := by
  have h : (4*i+1)%2 ≠ 0 := by omega
  simp only [walk, ite_eq_right h, run, groups, groupsEnd, base, step, elbow, localCell,
    w1, rect, vert, State.mk.injEq]
  grind

theorem walk2 (i : Nat) (x y : Int) :
    walk (4*i+2) x y = ⟨0,0,E,w2 (2*i) x y i⟩ := by
  have h : (4*i+2)%2 = 0 := by omega
  simp only [walk, ite_eq_left h, run, groups, groupsEnd, base, step, elbow, localCell,
    w2, rect, vert, State.mk.injEq]
  grind

theorem rotated_extra (i : Nat) (d : Dir) (x y a b : Int) :
    let m : Int := 2*i
    let uv := localCell d (x-a) (y-b)
    extra i uv.1 uv.2 = layers uv.1 uv.2 i +
      frame d x y a b 0 (m+1) (-m) 0 + frame d x y a b (-m-2) (m+1) 0 (m+2) := by
  simp only [extra]
  rw [frame_eq d x y a b _ _ _ _ (by omega) (by omega),
      frame_eq d x y a b _ _ _ _ (by omega) (by omega)]

theorem walk3 (i : Nat) (x y : Int) :
    walk (4*i+3) x y = ⟨0,0,E,w3 (2*i+2) x y i⟩ := by
  have h : (4*i+3)%2 ≠ 0 := by omega
  have e := rotated_extra i E x y 0 0
  have s := rotated_extra i S x y (-(2*i+2)) (2*i+2)
  have w := rotated_extra i W x y 0 (2*(2*i+2))
  have n := rotated_extra i N x y (2*i+2) (2*i+2)
  simp only [walk, ite_eq_right h, run, groups, groupsEnd, base, step, elbow, localCell,
    w3, frame, rect, vert, State.mk.injEq] at *
  grind


def shape1 (m x y : Int) : Prop :=
  Box 0 (2*m+1) (-m) (m+1) x y ∨
  Box (-m) 0 (-m) m x y ∨ Box (2*m+1) (3*m+1) (1-m) (m+1) x y ∨
  Box 1 (2*m+1) (-2*m) (-m) x y ∨ Box 0 (2*m) (m+1) (2*m+1) x y

def shape2 (m x y : Int) : Prop :=
  Box 0 (m+1) (-m) (2*m+2) x y ∨
  Box (-m) 0 (-m) m x y ∨ Box (m+1) (2*m+1) 2 (2*m+2) x y

def shape3 (m x y : Int) : Prop :=
  Box (-m) m 2 (2*m+2) x y ∨
  Box (-2*m-2) (-m) 1 (2*m+2) x y ∨ Box m (2*m+2) 2 (2*m+3) x y ∨
  Box (-m) (m+1) (-m) 2 x y ∨ Box (-m-1) m (2*m+2) (3*m+4) x y

theorem support1 (i : Nat) (x y : Int) :
    (walk (4*i+1) x y).score ≠ 0 ↔ shape1 (2*i) x y := by
  rw [walk1]
  simp only [w1, shape1, Box]
  rw [rect_hit (by omega) (by omega)]
  have e := layers_spec x y i
  have n := layers_spec (y+2*i) (2*i-x) i
  have w := layers_spec (2*(2*i)-x) (-y) i
  have s := layers_spec (2*i-y) (x-2*i) i
  simp only [patch, hit] at *
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> grind (splits := 30)

theorem support2 (i : Nat) (x y : Int) :
    (walk (4*i+2) x y).score ≠ 0 ↔ shape2 (2*i) x y := by
  rw [walk2]
  simp only [w2, shape2, Box]
  rw [rect_hit (by omega) (by omega)]
  have e := layers_spec x y i
  have w := layers_spec (2*i-x) (2*i+1-y) i
  simp only [patch, hit] at *
  grind (splits := 30)

theorem support3 (i : Nat) (x y : Int) :
    (walk (4*i+3) x y).score ≠ 0 ↔ shape3 (2*i) x y := by
  rw [walk3]
  simp only [w3, shape3, Box, extra]
  repeat rw [rect_hit (by omega) (by omega)]
  have e := layers_spec x y i
  have s := layers_spec (2*i+2-1-y) (x+(2*i+2)) i
  have w := layers_spec (-x-1) (2*(2*i+2)-1-y) i
  have n := layers_spec (y-(2*i+2)) (2*i+2-x-1) i
  simp only [patch, hit] at *
  by_cases hx : x < 0 <;> by_cases hy : y < 2*i+2 <;> grind (splits := 30)



-- Cardinality means that a duplicate-free list enumerates exactly the support.
def Counts (p : Int → Int → Prop) (n : Int) : Prop :=
  ∃ cells : List (Int × Int), cells.Nodup ∧
    (∀ x y, (x,y) ∈ cells ↔ p x y) ∧ (cells.length : Int) = n

theorem rowCount (l r b : Int) (hl : l ≤ r) :
    Counts (fun x y => l ≤ x ∧ x < r ∧ y = b) (r-l) := by
  refine ⟨(List.range (r-l).toNat).map (fun j : Nat => (l+(j : Int), b)), ?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    simp only [ne_eq, Prod.mk.injEq]
    intros
    omega
  · intro x y
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨j, hj, hx, hy⟩
      omega
    · intro h
      exact ⟨(x-l).toNat, by omega, by omega, by omega⟩
  · simp only [List.length_map, List.length_range]
    omega

theorem join {p q : Int → Int → Prop} {m n : Int}
    (hp : Counts p m) (hq : Counts q n) (h : ∀ x y, p x y → q x y → False) :
    Counts (fun x y => p x y ∨ q x y) (m+n) := by
  obtain ⟨a, ha, ea, na⟩ := hp
  obtain ⟨b, hb, eb, nb⟩ := hq
  refine ⟨a++b, List.nodup_append.mpr ⟨ha,hb,?_⟩, ?_, ?_⟩
  · rintro ⟨x,y⟩ hx _ hy rfl
    exact h x y ((ea x y).mp hx) ((eb x y).mp hy)
  · simp only [List.mem_append, ea, eb, implies_true]
  · rw [List.length_append, Int.natCast_add, na, nb]

theorem changeSet {p q : Int → Int → Prop} {m n : Int}
    (hp : Counts p m) (h : ∀ x y, p x y ↔ q x y) (e : m = n) : Counts q n := by
  rwa [← e, show q = p from funext fun x => funext fun y => propext (h x y).symm]

theorem boxCount (l r b t : Int) (hl : l ≤ r) (ht : b ≤ t) :
    Counts (Box l r b t) ((r-l)*(t-b)) := by
  suffices aux : ∀ h : Nat, Counts (Box l r b (b+h)) ((r-l)*h) by
    exact changeSet (aux (t-b).toNat) (by unfold Box; intros; omega)
      (by rw [Int.toNat_of_nonneg (by omega)])
  intro h
  induction h with
  | zero =>
    refine ⟨[], by simp, ?_, by simp⟩
    simp [Box]
  | succ h ih =>
    refine changeSet (join ih (rowCount l r (b+h) hl) ?_) ?_ ?_
    · unfold Box; intros; omega
    · unfold Box; intros; omega
    · grind

theorem count1 (m : Int) (hm : 0 ≤ m) : Counts (shape1 m) (12*m*m+4*m+1) := by
  unfold shape1
  refine changeSet (join (boxCount _ _ _ _ ?_ ?_) (join (boxCount _ _ _ _ ?_ ?_)
    (join (boxCount _ _ _ _ ?_ ?_) (join (boxCount _ _ _ _ ?_ ?_)
    (boxCount _ _ _ _ ?_ ?_) ?_) ?_) ?_) ?_) (fun _ _ => Iff.rfl) ?_
  all_goals first | (unfold Box; intros; omega) | omega | grind

theorem count2 (m : Int) (hm : 0 ≤ m) : Counts (shape2 m) (7*m*m+5*m+2) := by
  unfold shape2
  refine changeSet (join (boxCount _ _ _ _ ?_ ?_) (join (boxCount _ _ _ _ ?_ ?_)
    (boxCount _ _ _ _ ?_ ?_) ?_) ?_) (fun _ _ => Iff.rfl) ?_
  all_goals first | (unfold Box; intros; omega) | omega | grind

theorem count3 (m : Int) (hm : 0 ≤ m) : Counts (shape3 m) (12*m*m+20*m+8) := by
  unfold shape3
  refine changeSet (join (boxCount _ _ _ _ ?_ ?_) (join (boxCount _ _ _ _ ?_ ?_)
    (join (boxCount _ _ _ _ ?_ ?_) (join (boxCount _ _ _ _ ?_ ?_)
    (boxCount _ _ _ _ ?_ ?_) ?_) ?_) ?_) ?_) (fun _ _ => Iff.rfl) ?_
  all_goals first | (unfold Box; intros; omega) | omega | grind



def order (n : Nat) := n + (n-1)/3

def formula (n : Nat) : Int :=
  let z : Int := n
  if n = 0 then 0
  else if n%3 = 1 then (16*z*z - 24*z + 11)/3
  else if n%3 = 2 then (28*z*z - 82*z + 70)/9
  else (16*z*z - 56*z + 48)/3

theorem index (n : Nat) (hn : 0 < n) :
    order n % 4 ≠ 0 ∧ order n - order n / 4 = n := by
  unfold order
  omega

private theorem exact3 {a b : Int} (h : a = 3*b) : a/3 = b := by omega
private theorem exact9 {a b : Int} (h : a = 9*b) : a/9 = b := by omega

theorem first (i : Nat) : formula (3*i+1) = 12*(2*(i:Int))*(2*i)+4*(2*i)+1 := by
  simp only [formula, ite_eq_right (show 3*i+1 ≠ 0 by omega),
    ite_eq_left (show (3*i+1)%3 = 1 by omega)]
  apply exact3
  grind

theorem second (i : Nat) : formula (3*i+2) = 7*(2*(i:Int))*(2*i)+5*(2*i)+2 := by
  simp only [formula, ite_eq_right (show 3*i+2 ≠ 0 by omega),
    ite_eq_right (show (3*i+2)%3 ≠ 1 by omega), ite_eq_left (show (3*i+2)%3 = 2 by omega)]
  apply exact9
  grind

theorem third (i : Nat) : formula (3*i+3) = 12*(2*(i:Int))*(2*i)+20*(2*i)+8 := by
  simp only [formula, ite_eq_right (show 3*i+3 ≠ 0 by omega),
    ite_eq_right (show (3*i+3)%3 ≠ 1 by omega), ite_eq_right (show (3*i+3)%3 ≠ 2 by omega)]
  apply exact3
  grind

theorem residues (n : Nat) (hn : 0 < n) :
    ∃ i, n = 3*i+1 ∨ n = 3*i+2 ∨ n = 3*i+3 :=
  ⟨(n-1)/3, by omega⟩

def Encloses (k : Nat) (area : Int) : Prop :=
  (∀ x y, let s := walk k x y
          s.a = 0 ∧ s.b = 0 ∧ s.dir = E) ∧
  Counts (fun x y => (walk k x y).score ≠ 0) area

theorem appling (n : Nat) (hn : 0 < n) : Encloses (order n) (formula n) := by
  obtain ⟨i,rfl|rfl|rfl⟩ := residues n hn
  · rw [show order (3*i+1) = 4*i+1 by unfold order; omega, first]
    exact ⟨by simp [walk1], changeSet (count1 (2*i) (by omega))
      (fun x y => (support1 i x y).symm) rfl⟩
  · rw [show order (3*i+2) = 4*i+2 by unfold order; omega, second]
    exact ⟨by simp [walk2], changeSet (count2 (2*i) (by omega))
      (fun x y => (support2 i x y).symm) rfl⟩
  · rw [show order (3*i+3) = 4*i+3 by unfold order; omega, third]
    exact ⟨by simp [walk3], changeSet (count3 (2*i) (by omega))
      (fun x y => (support3 i x y).symm) rfl⟩

-- Coefficientwise form of (1-X^3)^3 A(X), with zero extension below index 1.
def numerator (n : Nat) : Int :=
  [0, 1, 2, 8, 54, 34, 72, 41, 20, 16].getD n 0

theorem generating (n : Nat) :
    formula n - 3*formula (n-3) + 3*formula (n-6) - formula (n-9) = numerator n := by
  by_cases h : n < 10
  · have small : ∀ j : Fin 10,
        formula j - 3*formula (j.val-3) + 3*formula (j.val-6) - formula (j.val-9) =
          numerator j := by decide
    exact small ⟨n,h⟩
  obtain ⟨i,hi⟩ := residues (n-9) (by omega)
  have hz : numerator n = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, n = k+10 := ⟨n-10, by omega⟩
    rw [hk]
    rfl
  rw [hz]
  rcases hi with h1|h2|h3
  · rw [h1, show n-6 = 3*(i+1)+1 by omega, show n-3 = 3*(i+2)+1 by omega,
        show n = 3*(i+3)+1 by omega, first, first, first, first]
    grind
  · rw [h2, show n-6 = 3*(i+1)+2 by omega, show n-3 = 3*(i+2)+2 by omega,
        show n = 3*(i+3)+2 by omega, second, second, second, second]
    grind
  · rw [h3, show n-6 = 3*(i+1)+3 by omega, show n-3 = 3*(i+2)+3 by omega,
        show n = 3*(i+3)+3 by omega, third, third, third, third]
    grind

#print axioms index
#print axioms appling
#print axioms generating
end Spirolateral
