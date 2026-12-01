import Init.Data.Rat

namespace PlaneColouring

/-- Exact coefficients in an arbitrarily long nested radical basis.
A coefficient at a nonempty tower is A + B√r, where A and B are in the tail. -/
def Tower : List Rat → Type
  | [] => Rat
  | _ :: ts => Tower ts × Tower ts

namespace Tower

instance decEq : (ts : List Rat) → DecidableEq (Tower ts)
  | [] => inferInstanceAs (DecidableEq Rat)
  | _ :: ts =>
    letI := decEq ts
    inferInstanceAs (DecidableEq (Tower ts × Tower ts))

def zero : (ts : List Rat) → Tower ts
  | [] => (0 : Rat)
  | _ :: ts => (zero ts, zero ts)

def one : (ts : List Rat) → Tower ts
  | [] => (1 : Rat)
  | _ :: ts => (one ts, zero ts)

def add : (ts : List Rat) → Tower ts → Tower ts → Tower ts
  | [], a, b => Rat.add a b
  | _ :: ts, (a,b), (c,d) => (add ts a c, add ts b d)

def sub : (ts : List Rat) → Tower ts → Tower ts → Tower ts
  | [], a, b => Rat.sub a b
  | _ :: ts, (a,b), (c,d) => (sub ts a c, sub ts b d)

def scale (k : Rat) : (ts : List Rat) → Tower ts → Tower ts
  | [], a => Rat.mul k a
  | _ :: ts, (a,b) => (scale k ts a, scale k ts b)

def mul : (ts : List Rat) → Tower ts → Tower ts → Tower ts
  | [], a, b => Rat.mul a b
  | r :: ts, (a,b), (c,d) =>
      (add ts (mul ts a c) (scale r ts (mul ts b d)),
        add ts (mul ts a d) (mul ts b c))

end Tower

abbrev TowerPoint (ts : List Rat) := Tower ts × Tower ts

def towerUnitTest (ts : List Rat) (p q : TowerPoint ts) : Bool :=
  let u := Tower.sub ts p.1 q.1
  let v := Tower.sub ts p.2 q.2
  decide (Tower.add ts (Tower.mul ts u u) (Tower.mul ts v v) = Tower.one ts)

end PlaneColouring
