import Order17Allocations

open Finset
open scoped BigOperators

namespace DegreeFiveOClique.Census

inductive Coordinate
  | arc (i j : Fin 4)
  | mask (m : Fin 16)
  deriving DecidableEq, Repr

/-- Coordinates are the two directions of each internal pair, then the
eleven multi-hit masks. Resources 0–3 are continuation degrees, 4–7
opposite degrees, 8 is surplus, 9–14 enforce orientation and 15 counts
columns. The single-bit columns use the four remaining degrees. -/
def axes1 : List (Slot × Coordinate) := [
  (⟨1, [9, 0, 8, 1, 8]⟩, .arc 0 1),
  (⟨1, [9, 5, 4]⟩, .arc 1 0),
  (⟨1, [10, 0, 8, 2, 8]⟩, .arc 0 2),
  (⟨1, [10, 6, 4]⟩, .arc 2 0),
  (⟨1, [11, 0, 8, 3, 8]⟩, .arc 0 3),
  (⟨1, [11, 7, 4]⟩, .arc 3 0),
  (⟨1, [12, 5, 2, 8]⟩, .arc 1 2),
  (⟨1, [12, 6, 1, 8]⟩, .arc 2 1),
  (⟨1, [13, 5, 3, 8]⟩, .arc 1 3),
  (⟨1, [13, 7, 1, 8]⟩, .arc 3 1),
  (⟨1, [14, 6, 3, 8]⟩, .arc 2 3),
  (⟨1, [14, 7, 2, 8]⟩, .arc 3 2),
  (⟨12, [8, 0, 1, 15]⟩, .mask 3),
  (⟨12, [8, 0, 2, 15]⟩, .mask 5),
  (⟨12, [8, 1, 2, 15]⟩, .mask 6),
  (⟨12, [8, 8, 0, 1, 2, 15]⟩, .mask 7),
  (⟨12, [8, 0, 3, 15]⟩, .mask 9),
  (⟨12, [8, 1, 3, 15]⟩, .mask 10),
  (⟨12, [8, 8, 0, 1, 3, 15]⟩, .mask 11),
  (⟨12, [8, 2, 3, 15]⟩, .mask 12),
  (⟨12, [8, 8, 0, 2, 3, 15]⟩, .mask 13),
  (⟨12, [8, 8, 1, 2, 3, 15]⟩, .mask 14),
  (⟨12, [8, 8, 8, 0, 1, 2, 3, 15]⟩, .mask 15)]

def axes2 : List (Slot × Coordinate) := [
  (⟨1, [9, 0, 8, 5]⟩, .arc 0 1),
  (⟨1, [9, 1, 8, 4]⟩, .arc 1 0),
  (⟨1, [10, 0, 8, 2, 8]⟩, .arc 0 2),
  (⟨1, [10, 6, 4]⟩, .arc 2 0),
  (⟨1, [11, 0, 8, 3, 8]⟩, .arc 0 3),
  (⟨1, [11, 7, 4]⟩, .arc 3 0),
  (⟨1, [12, 1, 8, 2, 8]⟩, .arc 1 2),
  (⟨1, [12, 6, 5]⟩, .arc 2 1),
  (⟨1, [13, 1, 8, 3, 8]⟩, .arc 1 3),
  (⟨1, [13, 7, 5]⟩, .arc 3 1),
  (⟨1, [14, 6, 3, 8]⟩, .arc 2 3),
  (⟨1, [14, 7, 2, 8]⟩, .arc 3 2),
  (⟨12, [8, 0, 1, 15]⟩, .mask 3),
  (⟨12, [8, 0, 2, 15]⟩, .mask 5),
  (⟨12, [8, 1, 2, 15]⟩, .mask 6),
  (⟨12, [8, 8, 0, 1, 2, 15]⟩, .mask 7),
  (⟨12, [8, 0, 3, 15]⟩, .mask 9),
  (⟨12, [8, 1, 3, 15]⟩, .mask 10),
  (⟨12, [8, 8, 0, 1, 3, 15]⟩, .mask 11),
  (⟨12, [8, 2, 3, 15]⟩, .mask 12),
  (⟨12, [8, 8, 0, 2, 3, 15]⟩, .mask 13),
  (⟨12, [8, 8, 1, 2, 3, 15]⟩, .mask 14),
  (⟨12, [8, 8, 8, 0, 1, 2, 3, 15]⟩, .mask 15)]

def axes (s : Nat) := if s = 1 then axes1 else axes2

def capacity (D : Fin 4 → ℤ) (r : Fin 16) : ℤ :=
  if h : r.val < 4 then D ⟨r.val,h⟩
  else if h : r.val < 8 then 4 - D ⟨r.val-4,by omega⟩
  else if r = 8 then D 0 + D 1 + D 2 + D 3 - 12
  else if r = 15 then 12 else 1

def coordinateValue (E : Fin 4 → Fin 4 → ℤ) (M : Fin 16 → ℤ) : Coordinate → Nat
  | .arc i j => (E i j).toNat
  | .mask m => (M m).toNat

def points (s : Nat) (E : Fin 4 → Fin 4 → ℤ) (M : Fin 16 → ℤ) :=
  (axes s).map fun (q,x) => (q, coordinateValue E M x)

def singles (M : Fin 16 → ℤ) (i : Fin 4) : Nat := (M (2^i.val : Nat)).toNat

def censusCode (s : Nat) (E : Fin 4 → Fin 4 → ℤ) (M : Fin 16 → ℤ) :=
  ((axes s).map fun p => coordinateValue E M p.2) ++ List.ofFn (singles M)

def censusSearch (s : Nat) (D : Fin 4 → ℤ) :=
  allocations (capacity D) ((axes s).map Prod.fst)

end DegreeFiveOClique.Census
