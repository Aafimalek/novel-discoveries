import Init
namespace FranklSixOverlap
def ch2 (n : Nat) : Nat := n*(n-1)/2
def cap (n : Nat) : Nat := 1+n+ch2 n
def lowerMin (x l : Nat) : List Nat → Nat
  | [] => 0
  | a::as => if l ≤ 1+x+ch2 a then 6+a-x else lowerMin x l as
def numAtoms (x l : Nat) := lowerMin x l (List.range (x+1))
def check (k d t : Nat) : Bool :=
  let b := ch2 k - 2*t + k + 8
  let l := b+d
  let w := l - (3*k+5)
  let m := k+3-(3*(d-2)+3)/4
  let v := max 3 ((6*t+d-1)/d)
  let g := ch2 (v-2) + 2*d - 1 - 3*t
  let p := numAtoms (k+4) b
  let r := numAtoms (k+2) (b+2)
  decide (cap m + 8 ≤ l + w*p + g*(r-p))
def row (k : Nat) : Bool :=
  ((List.range 9).map (·+2)).all (fun d =>
    if d > 2*((k-1)/2) then true
    else ((List.range (k*d/6)).map (·+1)).all (check k d))
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row9 : row 9 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row10 : row 10 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row11 : row 11 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row12 : row 12 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row13 : row 13 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row14 : row 14 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row15 : row 15 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row16 : row 16 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row17 : row 17 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row18 : row 18 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row19 : row 19 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row20 : row 20 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row21 : row 21 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row22 : row 22 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row23 : row 23 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row24 : row 24 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row25 : row 25 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row26 : row 26 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row27 : row 27 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row28 : row 28 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row29 : row 29 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row30 : row 30 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row31 : row 31 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row32 : row 32 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row33 : row 33 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row34 : row 34 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row35 : row 35 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row36 : row 36 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row37 : row 37 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row38 : row 38 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row39 : row 39 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row40 : row 40 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row41 : row 41 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row42 : row 42 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row43 : row 43 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row44 : row 44 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row45 : row 45 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row46 : row 46 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row47 : row 47 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row48 : row 48 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row49 : row 49 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row50 : row 50 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row51 : row 51 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem row52 : row 52 = true := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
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
end FranklSixOverlap
