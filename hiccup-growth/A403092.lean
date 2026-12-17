import Init

/-! Quantitative growth in Cloitre's A403092. Index j counts gaps already taken.
The queue starts at value j - 3. True denotes a missing value. -/
namespace Hiccup

structure Q where
  tape : List Bool
  live : Nat
  past : Nat
  deriving DecidableEq

def skip (s : List Bool) : Bool :=
  if s[0]? == some true then s[3]? == some true else s[5]? == some true

def tick (q : Q) : Q :=
  if skip q.tape then ⟨q.tape.tail ++ [false,true], 0, max q.past q.live⟩
  else ⟨q.tape.tail ++ [false], q.live + 1, q.past⟩

def run (q : Q) : Nat → Q
  | 0 => q
  | n+1 => run (tick q) n

theorem runs (q : Q) (n m : Nat) : run q (n+m) = run (run q n) m := by
  induction n generalizing q with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add, run, run, ih]

def st := run ⟨List.replicate 6 true,0,0⟩
def a (n : Nat) := n + (st (n-1)).tape.length - 4
def longest (n : Nat) := max (st n).past (st n).live

theorem advance (j n : Nat) : st (j+n) = run (st j) n := runs _ _ _
theorem step (j : Nat) : st (j+1) = tick (st j) := advance j 1

def z (n : Nat) := List.replicate n false
def g (t : Nat) := z (t-1) ++ [true]
def mark : List Bool := [false,false,true]

theorem zz (a b : Nat) : z (a+b) = z a ++ z b := by
  induction a with
  | zero => simp [z]
  | succ a ih => rw [Nat.succ_add]; simp [z,List.replicate_succ] at ih ⊢

/-- Scan the interior of a long block. -/
theorem middle (n u h : Nat) (x y : List Bool) :
    run ⟨z n ++ [false,false,false,false,false,true] ++ x ++ y,u,h⟩ n =
      ⟨[false,false,false,false,false,true] ++ x ++ y ++ z n,u+n,h⟩ := by
  induction n generalizing u y with
  | zero => simp [z,run]
  | succ n ih =>
    -- The read at displacement five still lies among the zeros.
    have test : skip (z (n+1) ++ [false,false,false,false,false,true] ++ x ++ y) = false := by
      rw [show z (n+1) = z 1 ++ z n by simp [z,List.replicate_succ]]
      simp only [List.append_assoc]
      rw [← List.append_assoc (z n), show z n ++ [false,false,false,false,false,true] =
          z 5 ++ z n ++ [true] by
            change z n ++ (z 5 ++ [true]) = _
            rw [← List.append_assoc, show z n ++ z 5 = z 5 ++ z n by
              rw [← zz,← zz,Nat.add_comm]]]
      rfl
    rw [run, tick]
    simp only [test, Bool.false_eq_true, ↓reduceIte]
    rw [show z (n+1) = false :: z n by simp [z,List.replicate_succ]]
    simp only [List.cons_append,List.tail_cons]
    rw [List.append_assoc _ y, ih]
    simp [z,List.append_assoc,Nat.add_comm,Nat.add_left_comm]

theorem look0 (a b c d : Bool) (w : List Bool) (u h : Nat) :
    tick ⟨false::a::b::c::d::false::w,u,h⟩ =
      ⟨(a::b::c::d::false::w) ++ [false],u+1,h⟩ := rfl
theorem look1 (a b c d : Bool) (w : List Bool) (u h : Nat) :
    tick ⟨false::a::b::c::d::true::w,u,h⟩ =
      ⟨(a::b::c::d::true::w) ++ [false,true],0,max h u⟩ := rfl
theorem near0 (a b : Bool) (w : List Bool) (u h : Nat) :
    tick ⟨true::a::b::false::w,u,h⟩ = ⟨(a::b::false::w) ++ [false],u+1,h⟩ := rfl
theorem near1 (a b : Bool) (w : List Bool) (u h : Nat) :
    tick ⟨true::a::b::true::w,u,h⟩ = ⟨(a::b::true::w) ++ [false,true],0,max h u⟩ := rfl

theorem big (n u h : Nat) (x : List Bool) :
    run ⟨mark ++ g (n+6) ++ (false::false::x),u,h⟩ (n+6) =
    ⟨mark ++ (false::false::x) ++ g (n+5) ++ z 2,2,max h (u+(n+3))⟩ := by
  have e : g (n+6) = z n ++ [false,false,false,false,false,true] := by
    change z (n+5) ++ [true] = _
    rw [zz,List.append_assoc]; rfl
  rw [e, show n+6 = 3+n+3 by omega, runs, runs]
  have first : run ⟨mark ++ (z n ++ [false,false,false,false,false,true]) ++
      (false::false::x),u,h⟩ 3 =
      Q.mk (z n ++ [false,false,false,false,false,true] ++ (false::false::x) ++ z 3) (u+3) h := by
    rw [show z n ++ [false,false,false,false,false,true] = z 5 ++ z n ++ [true] by
          change z n ++ (z 5 ++ [true]) = _
          rw [← List.append_assoc, show z n ++ z 5 = z 5 ++ z n by
            rw [← zz,← zz,Nat.add_comm]]]
    simp [run,look0,near0,mark,z,List.replicate_succ,List.append_assoc]
  rw [first,middle]
  rw [show g (n+5) = z 3 ++ z n ++ [false,true] by
        change z (n+4) ++ [true] = _
        rw [show n+4 = 3+n+1 by omega,zz,zz,List.append_assoc]; rfl,
      show u+(n+3) = u+3+n by omega]
  simp [run,look0,look1,mark,z,List.replicate_succ,List.append_assoc]

/-- Each scan leaves a three-cell marker. Two further zero cells suffice
for lookahead, including at a join between two scans. -/
def Scan (s e : List Bool) (u h v b : Nat) : Prop :=
  ∀ w, run ⟨mark ++ s ++ (z 2 ++ w),u,h⟩ s.length =
    ⟨mark ++ (z 2 ++ w) ++ e,v,b⟩

theorem join {s t e f : List Bool} {u h v b l m : Nat}
    (a₁ : Scan s e u h v b) (a₂ : Scan (z 2 ++ t) f v b l m) :
    Scan (s ++ (z 2 ++ t)) (e ++ f) u h l m := by
  intro w
  rw [List.length_append,runs, ← List.append_assoc mark, List.append_assoc (mark ++ s),
      List.append_assoc (z 2) t, a₁]
  simpa only [List.append_assoc] using a₂ (w ++ e)

theorem glen (n : Nat) : (g (n+1)).length = n+1 := by simp [g,z]

theorem gs (n : Nat) : g (n+3) = z 2 ++ g (n+1) := by
  change z (n+2) ++ [true] = z 2 ++ (z n ++ [true])
  rw [Nat.add_comm,zz,List.append_assoc]

theorem large (n u h : Nat) :
    Scan (g (n+6)) (g (n+5) ++ z 2) u h 2 (max h (u+(n+3))) := by
  intro w
  rw [glen (n+5), ← List.append_assoc _ (g (n+5)) (z 2)]
  exact big n u h w

theorem five (u h : Nat) : Scan (g 5) (z 5) u h (u+5) h := by
  intro w
  simp [run,look0,near0,g,mark,z,List.replicate_succ,List.append_assoc]

theorem four (u h : Nat) : Scan (g 4) (g 3 ++ z 2) u h 2 (max h (u+1)) := by
  intro w
  simp [run,look0,look1,near0,g,mark,z,List.replicate_succ,List.append_assoc]

theorem three (u h : Nat) : Scan (g 3) (g 2 ++ g 3) u h 0 (max (max h u) 1) := by
  intro w
  simp [run,look0,look1,near1,g,mark,z,List.replicate_succ,List.append_assoc]


def T : Nat → List Bool
  | 0 => g 10 ++ (g 4 ++ g 3)
  | 1 => g 11 ++ (g 5 ++ (g 4 ++ g 3))
  | r+2 => g (r+12) ++ T r

def B : Nat → List Bool
  | 0 => g 8 ++ (g 4 ++ g 3)
  | 1 => g 9 ++ (g 5 ++ (g 4 ++ g 3))
  | r+2 => g (r+10) ++ T r

theorem TB (r : Nat) : T r = z 2 ++ B r := by
  match r with
  | 0 | 1 => rfl
  | r+2 => rw [T,B,gs (r+9),List.append_assoc]

theorem pair {s e f : List Bool} {u h v b l m r : Nat}
    (a₁ : Scan s e u h v b) (a₂ : Scan (T r) f v b l m) :
    Scan (s ++ T r) (e ++ f) u h l m := by
  rw [TB r] at a₂ ⊢
  exact join a₁ a₂

theorem scanT (r u h : Nat) :
    Scan (T r) (B (r+1)) u h 0 (max h (u+(r+7))) := by
  match r with
  | 0 =>
    have e : max (max (max (max h (u+7)) (2+1)) 2) 1 = max h (u+7) := by omega
    rw [← e]
    have c := join (t := g 1) (four 2 (max h (u+7))) (three 2 _)
    have d := join (t := g 2 ++ g 3) (large 4 u h) c
    exact d
  | 1 =>
    have e : max (max (max (max h (u+8)) (2+5+1)) 2) 1 = max h (u+8) := by omega
    rw [← e]
    have c := join (t := g 1) (four 7 (max h (u+8))) (three 2 _)
    have d := join (t := g 2 ++ g 3) (five 2 (max h (u+8))) c
    have f := join (t := g 3 ++ (g 4 ++ g 3)) (large 5 u h) d
    exact f
  | r+2 =>
    have b := pair (large (r+6) u h) (scanT r 2 _)
    rw [show max (max h (u+(r+6+3))) (2+(r+7)) = max h (u+(r+2+7)) by omega,
        List.append_assoc, ← TB] at b
    exact b

def row (k r : Nat) := g k ++ T r

theorem nextRow (n r h : Nat) :
    run ⟨mark ++ row (n+6) r,0,h⟩ (row (n+6) r).length =
      ⟨mark ++ row (n+5) (r+1),0,max (max h (0+(n+3))) (2+(r+7))⟩ := by
  unfold row
  rw [List.length_append,runs, ← List.append_assoc mark,TB r,large n 0 h, ← TB r,
      List.append_assoc mark (T r), ← List.append_assoc mark,
      gs (n+2),List.append_assoc (z 2),scanT r 2]
  simp only [TB,List.append_assoc]

theorem merge (r h : Nat) :
    run ⟨mark ++ row 5 (r+1),0,h⟩ (row 5 (r+1)).length =
      ⟨mark ++ row (r+15) r,0,max h (5+(r+1+7))⟩ := by
  unfold row
  rw [List.length_append,runs, ← List.append_assoc mark,TB (r+1),five 0 h, ← TB (r+1),
      show z 5 = z 2 ++ z 3 by rfl, scanT (r+1) 5, B,gs (r+12)]
  simp only [List.append_assoc]
  rw [show g (r+13) = z 3 ++ g (r+10) by
        change z (r+12) ++ [true] = z 3 ++ (z (r+9) ++ [true])
        rw [show r+12 = 3+(r+9) by omega, zz,List.append_assoc]]
  simp only [List.append_assoc]

set_option maxHeartbeats 600000 in
theorem seed : st 94 = ⟨mark ++ row 11 0,0,10⟩ := by decide +kernel

