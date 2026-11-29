import Init
namespace FranklSixAllBlock
def ch2 (n : Nat) : Nat := n*(n-1)/2
def cap (n : Nat) : Nat := 1+n+ch2 n
def holesSearch (x l : Nat) : List Nat → Nat
  | [] => 0
  | a::as => if l ≤ 1+x+ch2 a then 6+a-x else holesSearch x l as
def holes (x l : Nat) := holesSearch x l (List.range (x+1))
def rowCheck (k d s r excluded vExtra : Nat) : Bool :=
  let u := ch2 k - s + k + 8
  let l := u+d+(if r=2 then 2 else 1)
  let m := k+4-d-r
  let w := l-(3*k+5)
  let v := max 4 (max ((3*s+2*d-1)/(2*d)) vExtra)
  let g := ch2 (v-2)-excluded
  let p := holes (k+4) u
  let q := holes (k+2) (u+2)
  decide (cap m + 2 ≤ l+w*p+g*(q-p))

def allocations : Nat → List (List Nat)
  | 2 => [[2]]
  | 3 => [[3],[1,2]]
  | 4 => [[4],[1,3],[2,2],[1,1,2]]
  | 5 => [[5],[1,4],[2,3],[1,1,3],[1,2,2],[1,1,1,2]]
  | _ => []

def budget : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 6
  | 5 => 10
  | _ => 0

def rank02 (k d : Nat) : Bool :=
  ((List.range (2*k*d/3-4)).map (·+5)).all (fun s =>
    (if s ≤ d*(d+3)/2 then rowCheck k d s 0 (3*s/2) 0 else true) &&
    rowCheck k d s 2 (3*s/2) 0)

def rank1 (k d : Nat) : Bool :=
  (allocations d).all (fun es =>
    let through := (es.map (fun e => e*(e+3)/2)).sum
    ((List.range ((k-1+budget d)/3)).map (·+1)).all (fun t =>
      let s := through+2*t
      if (es.length=1 ∧ 2*t>k-d-2) ∨ 3*s>2*k*d then true
      else rowCheck k d s 1 (s+t-d-1) (3*t-budget d+1)))

def row (k : Nat) : Bool :=
  [2,3,4,5].all (fun d => rank02 k d && rank1 k d)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row9 : row 9 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row10 : row 10 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row11 : row 11 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row12 : row 12 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row13 : row 13 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row14 : row 14 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row15 : row 15 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row16 : row 16 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row17 : row 17 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row18 : row 18 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row19 : row 19 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row20 : row 20 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row21 : row 21 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row22 : row 22 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row23 : row 23 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row24 : row 24 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row25 : row 25 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row26 : row 26 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row27 : row 27 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row28 : row 28 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row29 : row 29 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row30 : row 30 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row31 : row 31 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row32 : row 32 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row33 : row 33 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row34 : row 34 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row35 : row 35 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row36 : row 36 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row37 : row 37 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row38 : row 38 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row39 : row 39 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row40 : row 40 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row41 : row 41 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row42 : row 42 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row43 : row 43 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row44 : row 44 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row45 : row 45 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row46 : row 46 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row47 : row 47 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row48 : row 48 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row49 : row 49 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row50 : row 50 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row51 : row 51 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row52 : row 52 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem row53 : row 53 = true := by decide
#print axioms row9
#print axioms row10
#print axioms row11
#print axioms row12
#print axioms row13
#print axioms row14
#print axioms row15
#print axioms row16
#print axioms row17
#print axioms row18
#print axioms row19
#print axioms row20
#print axioms row21
#print axioms row22
#print axioms row23
#print axioms row24
#print axioms row25
#print axioms row26
#print axioms row27
#print axioms row28
#print axioms row29
#print axioms row30
#print axioms row31
#print axioms row32
#print axioms row33
#print axioms row34
#print axioms row35
#print axioms row36
#print axioms row37
#print axioms row38
#print axioms row39
#print axioms row40
#print axioms row41
#print axioms row42
#print axioms row43
#print axioms row44
#print axioms row45
#print axioms row46
#print axioms row47
#print axioms row48
#print axioms row49
#print axioms row50
#print axioms row51
#print axioms row52
#print axioms row53
end FranklSixAllBlock
