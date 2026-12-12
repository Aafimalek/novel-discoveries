import Order17Encoding
import Std.Sat.CNF.Relabel

open Std.Sat

namespace DegreeFiveOClique.PairCNF

set_option maxRecDepth 8000

/-- The generated symbols used up to the last pair assertion of the base encoder. -/
inductive Symbol
  | truth
  | arc (u v : Fin 17)
  | anti (u v : Fin 17)
  | missing (u mid v : Fin 17)
  | covered (u v : Fin 17)
  deriving DecidableEq, Repr

abbrev vertex := List.finRange 17
def pairs := vertex.flatMap fun u => (vertex.filter fun v => u < v).map fun v => (u,v)

def middles (u v : Fin 17) := vertex.filter fun w => w != u && w != v

def paths (u v : Fin 17) := (middles u v).map (fun w => (u,w,v)) ++
  (middles u v).map (fun w => (v,w,u))

def declares (u v : Fin 17) : List Symbol :=
  [.arc u v, .arc v u, .anti u v] ++
    (paths u v).flatMap (fun (x,w,y) => [.arc x w, .arc w y, .missing x w y]) ++
    [.covered u v]

/-- Reversing before deduplication retains the first allocation, which
is how the DIMACS encoder assigns variable numbers. -/
def symbols : List Symbol :=
  (Symbol.truth :: pairs.flatMap fun (u,v) => declares u v).reverse.dedup.reverse

/-- Mathlib represents positive DIMACS variable n as Nat index n−1. -/
def number (x : Symbol) := symbols.idxOf x

def value (B : Fin 17 → Fin 17 → Bool) : Symbol → Bool
  | .truth => true
  | .arc u v => B u v
  | .anti u v => !(B u v && B v u)
  | .missing x w y => !(B x w && B w y)
  | .covered u v => ((routeOptions u v).any fun path => path.all (fun e => B e.1 e.2))

def assignment (B : Fin 17 → Fin 17 → Bool) (id : Nat) : Bool :=
  (symbols[id]?).any (value B)

private theorem assignment_at (B : Fin 17 → Fin 17 → Bool) {x : Symbol} (h : x ∈ symbols) :
    assignment B (number x) = value B x := by
  simp [assignment,number,List.getElem?_idxOf h]

def options (u v : Fin 17) : CNF.Clause Symbol :=
  [(.arc u v,true),(.arc v u,true)] ++
    (paths u v).map fun (x,w,y) => (.missing x w y,false)

/-- Original gate directions, input order and unit clauses of the
orientation and pair-coverage assertions in `order17/rawcnf.py`. -/
def pairClauses (number : Symbol → Nat) (u v : Fin 17) : CNF Nat :=
  let gate (x : Symbol) (ls : CNF.Clause Symbol) := CaseCNF.orGate (number x) (ls.relabel number)
  gate (.anti u v) [(.arc u v,false), (.arc v u,false)] ++ [[(number (.anti u v),true)]] ++
    (paths u v).flatMap (fun (x,w,y) =>
      gate (.missing x w y) [(.arc x w,false), (.arc w y,false)]) ++
    gate (.covered u v) (options u v) ++ [[(number (.covered u v),true)]]

def basePairs : CNF Nat :=
  [[(number .truth,true)]] ++ pairs.flatMap (fun (u,v) => pairClauses number u v)

private theorem names_of_mem {u v : Fin 17} (hp : (u,v) ∈ pairs) {x : Symbol}
    (hx : x ∈ declares u v) : x ∈ symbols := by
  simp only [symbols, List.mem_reverse, List.mem_dedup, List.mem_cons]
  exact Or.inr (List.mem_flatMap.mpr ⟨(u,v),hp,hx⟩)

attribute [local irreducible] number assignment

private theorem eval_options (B : Fin 17 → Fin 17 → Bool) (u v : Fin 17) :
    (options u v).eval (value B) = value B (.covered u v) := by
  simp [options, value, routeOptions, paths, middles, vertex, CNF.Clause.eval,
    List.any_append, List.any_map, Function.comp_def, Bool.or_assoc]

private theorem pair_sat (B : Fin 17 → Fin 17 → Bool) (h : Oclique B) {u v : Fin 17}
    (number : Symbol → Nat) (asg : Nat → Bool) (hp : (u,v) ∈ pairs)
    (av : ∀ {x : Symbol}, x ∈ declares u v → asg (number x) = value B x) :
    (pairClauses number u v).Sat asg := by
  have huv : u < v := by
    rcases List.mem_flatMap.mp hp with ⟨i,_,hi⟩
    rcases List.mem_map.mp hi with ⟨j,hj,he⟩
    cases he
    exact of_decide_eq_true (List.mem_filter.mp hj).2
  have h₁ : asg (number (.arc u v)) = B u v := av (by simp [declares])
  have h₂ : asg (number (.arc v u)) = B v u := av (by simp [declares])
  have ha : asg (number (.anti u v)) = true :=
    (av (by simp [declares])).trans (by simpa [value] using noOpposed_sat B h u v)
  have hc : asg (number (.covered u v)) = true :=
    (av (by simp [declares])).trans (routeOptions_sat B h huv.ne)
  have hm {x w y} (ht : (x,w,y) ∈ paths u v) :
      asg (number (.arc x w)) = B x w ∧
      asg (number (.arc w y)) = B w y ∧
      asg (number (.missing x w y)) = !(B x w && B w y) := by
    have mem {a : Symbol} (ha : a ∈ [.arc x w,.arc w y,.missing x w y]) : a ∈ declares u v := by
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨(x,w,y),ht,ha⟩
    exact ⟨av (mem (by simp)), av (mem (by simp)), av (mem (by simp))⟩
  have ho : ((options u v).relabel number).eval (asg) = true := by
    rw [CNF.Clause.eval_relabel]
    have eq : (options u v).eval (asg ∘ number) = (options u v).eval (value B) := by
      apply CNF.Clause.eval_congr
      intro x hx
      have mem (b : Bool) (hh : (x,b) ∈ options u v) : x ∈ declares u v := by
        simp only [options,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hh
        rcases hh with (he | he) | ⟨⟨a,w,y⟩,ht,he⟩
        · cases he; simp [declares]
        · cases he; simp [declares]
        · cases he
          apply List.mem_append_left
          apply List.mem_append_right
          exact List.mem_flatMap.mpr ⟨(a,w,y),ht,by simp⟩
      change asg (number x) = value B x
      rcases hx with hx | hx
      · exact av (x := x) (mem false hx)
      · exact av (x := x) (mem true hx)
    rw [eq, eval_options]
    exact routeOptions_sat B h huv.ne
  simp only [pairClauses, CNF.Sat, CNF.eval_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · apply CaseCNF.orGate_sat
    rw [ha]
    have hn := noOpposed_sat B h u v
    cases p : B u v <;> cases q : B v u <;>
      simp_all [CNF.Clause.relabel, CNF.Clause.eval,h₁,h₂]
  · simp [CNF.eval, CNF.Clause.eval,ha]
  · apply List.all_eq_true.mpr
    intro c hc'
    obtain ⟨⟨x,w,y⟩, ht, hx⟩ := List.mem_flatMap.mp hc'
    obtain ⟨ax,ay,am⟩ := hm ht
    apply List.all_eq_true.mp (CaseCNF.orGate_sat _ _ _ ?_) c hx
    cases a : B x w <;> cases b : B w y <;> simp [CNF.Clause.relabel, CNF.Clause.eval,ax,ay,am,a,b]
  · exact CaseCNF.orGate_sat _ _ _ (hc.trans ho.symm)
  · simp [CNF.eval, CNF.Clause.eval,hc]

/-- Every oriented clique supplies a single valuation of all the numeric
DIMACS variables satisfying the complete base pair block. -/
theorem basePairs_sat (B : Fin 17 → Fin 17 → Bool) (h : Oclique B) :
    basePairs.Sat (assignment B) := by
  have ht : Symbol.truth ∈ symbols := by simp [symbols]
  change basePairs.eval _ = true
  rw [basePairs, CNF.eval_append, Bool.and_eq_true]
  refine ⟨by simp [CNF.eval, CNF.Clause.eval, assignment_at B ht, value], ?_⟩
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨⟨u,v⟩,hp,hc⟩ := List.mem_flatMap.mp hc
  exact List.all_eq_true.mp (pair_sat B h number (assignment B) hp
    (fun hx => assignment_at B (names_of_mem hp hx))) c hc

#print axioms basePairs_sat

end DegreeFiveOClique.PairCNF
