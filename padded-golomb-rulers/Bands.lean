import Lean

namespace Golomb.Bands
open Lean Meta

structure Row where
  lower : Nat  -- eighths of a height
  upper : Nat
  num : Nat    -- the full-word upper bound, divided by height
  den : Nat
  deriving Repr

/-- Decode numeric inputs at elaboration time. The kernel checks the inequalities on
the resulting literals. The interpretation as upper bounds comes from Williams. -/
private def loadRows (src : String) : Except String (Array Row) := do
  let doc ← Json.parse src
  let schedules ← doc.getObjVal? "schedules"
  let mut rows := #[]
  for (name, offset) in [("odd", 1), ("even", 2)] do
    let group ← schedules.getObjVal? name
    let bands ← (← group.getObjVal? "bands").getArr?
    unless bands.size == 1576 do throw "wrong band count"
    let number := fun (s : String) => match s.toNat? with
      | some n => Except.ok n
      | none => Except.error "expected a natural number"
    let asRatio := fun (s : String) => do
      match s.splitOn "/" with
      | [a,b] => return (← number a, ← number b)
      | [a] => return (← number a, 1)
      | _ => throw "invalid ratio"
    for i in [:bands.size] do
      let row := bands[i]!
      let j ← (← row.getObjVal? "band").getNat?
      unless j == i+24 do throw "unexpected band index"
      let (n,v) ← asRatio (← (← row.getObjVal? "upper").getStr?)
      rows := rows.push ⟨j,j+1,n,v⟩
    let lines ← (← group.getObjVal? "exceptional_lines").getArr?
    unless lines.size == 3 do throw "wrong exceptional-line count"
    for i in [:3] do
      let row := lines[i]!
      let s ← (← row.getObjVal? "slope").getNat?
      let c ← (← row.getObjVal? "intercept").getNat?
      unless s == 2*(i+2) && c == offset*(i+2) do throw "unexpected exceptional line"
      let (n,v) ← asRatio (← (← row.getObjVal? "generic_upper").getStr?)
      rows := rows.push ⟨8*s,8*s+1,n,v⟩
  return rows

private def source := include_str "williams-middle.json"

elab "boundsTable%" : term => do
  let .ok rows := loadRows source | throwError "invalid Williams certificate"
  let entries := rows.map fun r =>
    mkApp4 (mkConst ``Row.mk) (mkNatLit r.lower) (mkNatLit r.upper)
      (mkNatLit r.num) (mkNatLit r.den)
  return ← mkListLit (mkConst ``Row) entries.toList

set_option maxRecDepth 20000
set_option maxHeartbeats 0
noncomputable def table : List Row := boundsTable%

def charge (row : Row) := 3*(row.upper/8+2)+5

def safe (row : Row) : Bool :=
  0 < row.den && 216*(8*row.num) + 8*charge row*row.den ≤ 216*(row.lower*row.den)

theorem tableChecked : table.length = 3158 ∧ table.all safe = true := by decide +kernel

private theorem scale (a b c h : Nat) (hh : 216 ≤ h) (hc : 216*a+b ≤ 216*c) :
    h*a+b ≤ h*c := by
  have le : a ≤ c := by omega
  have hm := Nat.mul_le_mul_left (h-216) le
  have e : h = 216+(h-216) := by omega
  calc h*a+b = (216+(h-216))*a+b := by rw [← e]
       _ ≤ (216+(h-216))*c := by simp only [Nat.add_mul]; omega
       _ = h*c := by rw [← e]

/-- Each archived ordinate implies the required padded bound throughout its band,
at arbitrary height. This checks the rational-to-integer step for marked pairs. -/
theorem transfer (row : Row) (member : row ∈ table) (h d r : Nat)
    (hh : 216 ≤ h) (lo : row.lower*h ≤ 8*d) (hi : 8*d ≤ row.upper*h)
    (full : r*row.den ≤ h*row.num) : r + 3*(d/h+2)+4 < d := by
  have cert := List.all_eq_true.mp tableChecked.2 row member
  simp only [safe, Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨hv, hc⟩ := cert
  have quota : d/h ≤ row.upper/8 := by
    have m := Nat.mul_le_mul_left 8 (Nat.div_mul_le_self d h)
    rw [← Nat.mul_assoc] at m
    have k := Nat.le_trans m hi
    have u := Nat.le_of_mul_le_mul_right k (by omega)
    omega
  have a := scale _ _ _ h hh hc
  have b := Nat.mul_le_mul_left 8 full
  have c := Nat.mul_le_mul_right row.den lo
  have total : (r+charge row)*(8*row.den) ≤ d*(8*row.den) := by
    rw [Nat.add_mul]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at b c a ⊢
    omega
  have enough := Nat.le_of_mul_le_mul_right total (by omega)
  unfold charge at enough
  omega

#print axioms tableChecked
#print axioms transfer
end Golomb.Bands
