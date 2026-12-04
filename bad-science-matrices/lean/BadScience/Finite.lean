import Std

namespace BadScience
structure Oct where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  h : Int
deriving Repr, DecidableEq

def zero : Oct := ⟨0,0,0,0,0,0,0,0⟩
def plus (x y : Oct) : Oct :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f,x.g+y.g,x.h+y.h⟩
def normSq (x : Oct) : Int :=
  x.a*x.a+x.b*x.b+x.c*x.c+x.d*x.d+x.e*x.e+x.f*x.f+x.g*x.g+x.h*x.h
def suffix (x : Oct) : Oct :=
  let g := x.g+x.h
  let f := x.f+g
  let e := x.e+f
  let d := x.d+e
  let c := x.c+d
  let b := x.b+c
  ⟨x.a+b,b,c,d,e,f,g,x.h⟩
def leOct (x y : Oct) : Bool :=
  x.a ≤ y.a && x.b ≤ y.b && x.c ≤ y.c && x.d ≤ y.d &&
  x.e ≤ y.e && x.f ≤ y.f && x.g ≤ y.g && x.h ≤ y.h
structure Vertex where
  v : Oct
  s : Oct
def mkVertex (v : Oct) : Vertex := ⟨v, suffix v⟩
def signAt (n i : Nat) : Int := if n.testBit i then 1 else -1
def vertex (n : Nat) : Vertex := mkVertex
  ⟨signAt n 0, signAt n 1, signAt n 2, signAt n 3,
   signAt n 4, signAt n 5, signAt n 6, signAt n 7⟩
def board := ((List.range 256).reverse.map vertex)

-- Lower bound on the square of (64-2m)+(2m-32)√3, compared exactly in Z[√3].
def surdNonneg (a b : Int) : Bool :=
  if b ≥ 0 then a ≥ 0 || a*a ≤ 3*b*b else a ≥ 0 && 3*b*b ≤ a*a
def within (m : Nat) (z : Oct) : Bool :=
  let a := 64-2*(m : Int)
  let b := 2*(m : Int)-32
  surdNonneg (a*a+3*b*b-normSq z) (2*a*b)

def check : Nat → List Vertex → Nat → Oct → Bool
  | 0, _, m, z => m == 47 && within m z
  | _+1, [], m, z => within m z
  | fuel+1, p::ps, m, z =>
    if m == 47 then within m z else
    check fuel (ps.filter (fun q => !(leOct q.s p.s))) m z &&
    check fuel ps (m+1) (plus z p.v)

end BadScience
