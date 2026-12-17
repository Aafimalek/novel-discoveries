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

/- The row clock. The mixed term pays for a merge even though r decreases. -/
def U (r k : Nat) := r^3 + 60*r^2 + 12*r*k + 500*r + 100*k + 2000

theorem lenT (r : Nat) :
    4*(T r).length = r^2 + 22*r + 68 + r%2 := by
  match r with
  | 0 | 1 => decide
  | r+2 =>
    rw [T,List.length_append,glen (r+11)]
    have e := lenT r
    rw [show (r+2)%2 = r%2 by omega]
    grind

theorem lenRow {k : Nat} (r : Nat) (hk : 5 ≤ k) :
    4*(row k r).length = r^2 + 22*r + 68 + r%2 + 4*k := by
  have e : (g k).length = k := by simp [g,z]; omega
  rw [row,List.length_append,e]
  have := lenT r
  omega

theorem upper (r k : Nat) (hk : k ≤ r+15) : U r k ≤ (r+25)^3 := by
  have := Nat.mul_le_mul_left r hk
  unfold U
  grind

theorem clock1 (r k j d : Nat)
    (a₀ : r^3 ≤ 12*j) (a₁ : 12*j ≤ U r (k+6))
    (hd : 4*d = r^2 + 22*r + 68 + r%2 + 4*(k+6)) :
    (r+1)^3 ≤ 12*(j+d) ∧ 12*(j+d) ≤ U (r+1) (k+5) := by
  unfold U at *
  have : r%2 ≤ 1 := by omega
  grind

theorem clock2 (r j d : Nat)
    (a₀ : (r+1)^3 ≤ 12*j) (a₁ : 12*j ≤ U (r+1) 5)
    (hd : 4*d = (r+1)^2 + 22*(r+1) + 68 + (r+1)%2 + 4*5) :
    r^3 ≤ 12*(j+d) ∧ 12*(j+d) ≤ U r (r+15) := by
  unfold U at *
  have : (r+1)%2 ≤ 1 := by omega
  grind

structure Good (j k r h : Nat) : Prop where
  eq : st j = ⟨mark ++ row k r,0,h⟩
  lo : 5 ≤ k
  hi : k ≤ r+15
  sum : 11 ≤ k+r
  record : r+8 ≤ h ∧ h ≤ r+14 ∧ (k = 5 → h ≤ r+13)
  time : r^3 ≤ 12*j ∧ 12*j ≤ U r k

theorem initial : Good 94 11 0 10 := by
  constructor
  · exact seed
  all_goals decide

theorem move {j k r h : Nat} (q : Good j k r h) :
    ∃ k' r' h', Good (j+(row k r).length) k' r' h' ∧ r' ≤ r+1 := by
  obtain ⟨eq,lo,hi,su,rec₀,t₀,t₁⟩ := q
  have len := lenRow r lo
  by_cases e : k = 5
  · subst k
    obtain ⟨s,rfl⟩ : ∃ s, r = s+1 := ⟨r-1,by omega⟩
    refine ⟨s+15,s,max h (5+(s+1+7)),⟨?_,by omega,by omega,by omega,by omega,
      clock2 s j _ t₀ t₁ len⟩,by omega⟩
    rw [advance,eq,merge]
  · obtain ⟨n,rfl⟩ : ∃ n, k = n+6 := ⟨k-6,by omega⟩
    refine ⟨n+5,r+1,max (max h (0+(n+3))) (2+(r+7)),⟨?_,by omega,by omega,by omega,
      by omega,clock1 r n j _ t₀ t₁ len⟩,by omega⟩
    rw [advance,eq,nextRow]

theorem cover (n : Nat) (hn : 94 ≤ n) :
    ∃ j k r h, Good j k r h ∧ j ≤ n ∧ n < j+(row k r).length := by
  induction hn with
  | refl => exact ⟨94,11,0,10,initial,by decide,by decide⟩
  | @step n _ ih =>
    obtain ⟨j,k,r,h,q,l,b⟩ := ih
    by_cases e : n+1 < j+(row k r).length
    · exact ⟨j,k,r,h,q,by omega,e⟩
    obtain ⟨K,R,H,Q₁,_⟩ := move q
    have := lenRow R Q₁.lo
    exact ⟨_,_,_,_,Q₁,by omega,by omega⟩

theorem mono {i j : Nat} (h : i ≤ j) :
    (st i).tape.length ≤ (st j).tape.length ∧ longest i ≤ longest j := by
  induction h with
  | refl => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @step j _ ih =>
    unfold longest at *
    rw [step,tick]
    split <;> simp only [List.length_append,List.length_tail,List.length_cons,List.length_nil] <;> omega

theorem size (i : Nat) : 6 ≤ (st i).tape.length := (mono (Nat.zero_le i)).1

theorem endpoint {j k r h : Nat} (q : Good j k r h) :
    r^3 ≤ 12*j ∧ 12*j ≤ (r+25)^3 ∧
    r^2 ≤ 4*((st j).tape.length-4) ∧ 4*((st j).tape.length-4) ≤ (r+16)^2 ∧
    r+8 ≤ longest j ∧ longest j ≤ r+14 := by
  refine ⟨q.time.1,Nat.le_trans q.time.2 (upper r k q.hi),?_⟩
  unfold longest
  rw [q.eq,List.length_append,show mark.length = 3 by rfl]
  have := lenRow r q.lo
  have := q.hi
  have := q.record
  rw [show (r+16)^2 = r^2+32*r+256 by grind]
  simp only [Nat.max_zero]
  omega

/-- Joint bounds with a common integer scale. -/
theorem growth (n : Nat) (hn : 94 ≤ n) :
    ∃ r : Nat, r^3 ≤ 12*n ∧ 12*n ≤ (r+26)^3 ∧
      r^2 ≤ 4*(a (n+1)-(n+1)) ∧ 4*(a (n+1)-(n+1)) ≤ (r+17)^2 ∧
      r+8 ≤ longest n ∧ longest n ≤ r+15 := by
  obtain ⟨j,k,r,h,q,l,b⟩ := cover n hn
  obtain ⟨K,R,H,Q₁,p⟩ := move q
  have := endpoint q
  have := endpoint Q₁
  have := mono l
  have := mono (Nat.le_of_lt b)
  have := size n
  have : (R+25)^3 ≤ (r+26)^3 := Nat.pow_le_pow_left (by omega) _
  have : (R+16)^2 ≤ (r+17)^2 := Nat.pow_le_pow_left (by omega) _
  refine ⟨r,?_⟩
  unfold a
  rw [Nat.add_sub_cancel]
  omega

/- Recover the ordinary earlier-membership definition, including negative
queries. We add three to both sides so the first query fits in Nat. -/
def seen (j i : Nat) : Prop := ∃ k, k ≤ j ∧ a (k+1)+3 = i

theorem pos (j : Nat) : a (j+1)+3 = j+(st j).tape.length := by
  have := size j
  simp only [a,Nat.add_sub_cancel]
  omega

theorem memory (j i : Nat) (hi : i < (st j).tape.length) :
    (st j).tape[i]? = some false ↔ seen j (j+i) := by
  induction j generalizing i with
  | zero =>
    change (List.replicate 6 true)[i]? = some false ↔ _
    rw [List.getElem?_replicate]
    simp [seen, pos]
    omega
  | succ j ih =>
    have sz := size j
    have old : seen (j+1) (j+1+i) ↔ seen j (j+1+i) := by
      constructor
      · rintro ⟨k,hk,e⟩
        have := pos (j+1)
        have : k ≠ j+1 := by intro b; subst k; omega
        exact ⟨k,by omega,e⟩
      · rintro ⟨k,hk,e⟩
        exact ⟨k,by omega,e⟩
    rw [old]
    rw [step] at hi ⊢
    by_cases cut : i < (st j).tape.tail.length
    · have b := ih (i+1) (by simp at cut; omega)
      rw [show j+1+i = j+(i+1) by omega]
      unfold tick
      split <;> rw [List.getElem?_append_left cut,List.getElem?_tail,b]
    · have e : seen j (j+1+i) ↔ i = (st j).tape.tail.length := by
        constructor
        · rintro ⟨k,hk,ek⟩
          have := (mono hk).1
          rw [pos] at ek
          simp at cut ⊢
          omega
        · intro b
          exact ⟨j,by omega,by rw [pos]; simp at b; omega⟩
      rw [e]
      unfold tick at hi ⊢
      split <;> rename_i c <;> simp only [c,↓reduceIte,Bool.false_eq_true,
        List.length_append,List.length_cons,List.length_nil] at hi <;>
        rw [List.getElem?_append_right (Nat.le_of_not_gt cut)]
      all_goals
        by_cases b : i = (st j).tape.tail.length
        · simp [b]
        · have : i - (st j).tape.tail.length = 1 := by omega
          rw [this,iff_false_intro b]
          decide

theorem missing (j i : Nat) (hi : i ≤ 5) :
    ((st j).tape[i]? == some true) = true ↔ ¬seen j (j+i) := by
  have sz := size j
  rw [← memory j i (by omega),List.getElem?_eq_getElem (by omega)]
  cases (st j).tape[i] <;> decide

theorem gap (j : Nat) :
    a (j+2) = a (j+1) + if skip (st j).tape then 2 else 1 := by
  have p := pos j
  have q := pos (j+1)
  have := size j
  rw [show j+1+1 = j+2 by omega,step,tick] at q
  split <;> rename_i h <;> simp [h] at q <;> omega

theorem recurrence (j : Nat) :
    a 1 = 3 ∧
    (a (j+2) = a (j+1)+1 ↔
      (seen j j ∧ seen j (j+5)) ∨ (¬seen j j ∧ seen j (j+3))) ∧
    (a (j+2) = a (j+1)+1 ∨ a (j+2) = a (j+1)+2) := by
  refine ⟨by rfl,?_⟩
  rw [gap,skip]
  have p := missing j 0 (by decide)
  have q := missing j 3 (by decide)
  have t := missing j 5 (by decide)
  simp only [Nat.add_zero] at p
  split <;> split <;> simp_all <;> grind

/-- Gaps with zero-based numbers i through j-1 are all one. -/
def Ones (i j : Nat) := ∀ k, i ≤ k → k < j → a (k+2) = a (k+1)+1

theorem liveBound (j : Nat) : (st j).live ≤ j := by
  induction j with
  | zero => exact Nat.le_refl 0
  | succ j ih => rw [step,tick]; split <;> simp <;> omega

theorem suffixOnes (i j : Nat) (h : i ≤ j) :
    Ones i j ↔ j ≤ i + (st j).live := by
  induction j with
  | zero => simp [Ones]
  | succ j ih =>
    by_cases b : i ≤ j
    · have e : Ones i (j+1) ↔ Ones i j ∧ a (j+2) = a (j+1)+1 := by
        constructor
        · intro o
          exact ⟨fun k p q => o k p (by omega),o j b (by omega)⟩
        · rintro ⟨o,t⟩ k p q
          by_cases f : k = j
          · subst k; exact t
          · exact o k p (by omega)
      rw [e,ih b,gap,step,tick]
      split <;> simp <;> omega
    · have : i = j+1 := by omega
      subst i
      exact iff_of_true (fun k p q => by omega) (by omega)

/-- A run of at least l occurs among the first n gaps exactly when
l does not exceed the reported record. -/
theorem longest_spec (n l : Nat) :
    l ≤ longest n ↔ ∃ i, i+l ≤ n ∧ Ones i (i+l) := by
  constructor
  · induction n with
    | zero =>
      intro le
      change l ≤ 0 at le
      exact ⟨0,by omega,fun k p q => by omega⟩
    | succ n ih =>
      intro le
      by_cases e : l ≤ longest n
      · obtain ⟨i,b,o⟩ := ih e
        exact ⟨i,by omega,o⟩
      · have d : l ≤ (st (n+1)).live := by
          unfold longest at *
          rw [step,tick] at le ⊢
          by_cases f : skip (st n).tape = true
          · rw [ite_eq_left f] at le ⊢
            change l ≤ max (max (st n).past (st n).live) 0 at le
            omega
          · rw [ite_eq_right f] at le ⊢
            change l ≤ max (st n).past ((st n).live + 1) at le
            change l ≤ (st n).live + 1
            omega
        have := liveBound (n+1)
        refine ⟨n+1-l,by omega,?_⟩
        rw [show n+1-l+l = n+1 by omega,suffixOnes _ _ (by omega)]
        omega
  · rintro ⟨i,b,o⟩
    have d := (suffixOnes i (i+l) (by omega)).mp o
    have t := (mono b).2
    unfold longest at *
    omega

theorem cubeFloor (x : Nat) : ∃ t : Nat, t^3 ≤ x ∧ x < (t+1)^3 := by
  induction x with
  | zero => exact ⟨0,by decide⟩
  | succ x ih =>
    obtain ⟨t,l,u⟩ := ih
    by_cases e : x+1 < (t+1)^3
    · exact ⟨t,by omega,e⟩
    have : (t+1)^3 < (t+1+1)^3 := by grind
    exact ⟨t+1,by omega,by omega⟩

/-- Explicit errors at the same index, using the integer cube root of 12n. -/
theorem estimates (n : Nat) (hn : 94 ≤ n) :
    ∃ t : Nat, t^3 ≤ 12*n ∧ 12*n < (t+1)^3 ∧
      t^2 ≤ 4*(a n-n) + 52*t + 4 ∧ 4*(a n-n) ≤ (t+17)^2 ∧
      t ≤ longest n + 18 ∧ longest n ≤ t + 15 := by
  obtain ⟨t,l,u⟩ := cubeFloor (12*n)
  obtain ⟨r,b,c,d,e,f,g₀⟩ := growth n hn
  have p : r ≤ t := by
    apply Classical.byContradiction
    intro h
    have : (t+1)^3 ≤ r^3 := Nat.pow_le_pow_left (by omega) _
    omega
  have q : t ≤ r+26 := by
    apply Classical.byContradiction
    intro h
    have : (r+26+1)^3 ≤ t^3 := Nat.pow_le_pow_left (by omega) _
    have : (r+26)^3 < (r+26+1)^3 := by grind
    omega
  have rel : a (n+1) = a n + 1 ∨ a (n+1) = a n + 2 := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    exact (recurrence m).2.2
  have sq : t^2 ≤ r^2 + 52*t := by
    have := Nat.mul_le_mul_left t q
    have := Nat.mul_le_mul_left r q
    grind
  have : (r+17)^2 ≤ (t+17)^2 := Nat.pow_le_pow_left (by omega) _
  exact ⟨t,l,u,by omega,by omega,by omega,by omega⟩

#print axioms recurrence
#print axioms longest_spec
#print axioms growth
#print axioms estimates
end Hiccup
