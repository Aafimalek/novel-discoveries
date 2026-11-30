import Mathlib.Tactic.Sat.FromLRAT

/-!
# Tiled kernel check that every clause of a staged core passes a Boolean checker

`rup_core` (in `FastRupDriver`) defines the core as a balanced tree of `Sat.Fmla.and`
nodes `root.formula.lo.hi` with leaves of at most 32 clauses.  `rup_core_check` proves
`leaf.all p = true` for every leaf by `Eq.refl true` (evaluated by the kernel, one small
declaration per leaf), joins the leaves up the tree with `all_and_of`, and finally states
`root.cnf.all p = true`.  Splitting the evaluation keeps each kernel check small.
-/

open Lean Elab Command Term Meta

namespace LatinGap.SmallCheck

theorem all_and_of {p : Sat.Clause → Bool} {a b : Sat.Fmla} (ha : a.all p = true)
    (hb : b.all p = true) : (Sat.Fmla.and a b).all p = true := by
  simp [Sat.Fmla.and, List.all_append, ha, hb]

private def nodeName (root family : Name) (lo hi : Nat) : Name :=
  Name.num (Name.num (root ++ family) lo) hi

/-- Must agree with `tileWidth` of `FastRupDriver`. -/
private def tileWidth : Nat := 32

private def allTrue (f p : Expr) : Expr :=
  mkApp3 (Lean.mkConst ``Eq [Level.one]) (Lean.mkConst ``Bool)
    (mkApp3 (Lean.mkConst ``List.all [Level.zero]) (Lean.mkConst ``Sat.Clause) f p) (Lean.mkConst ``Bool.true)

private partial def checkTree (root : Name) (p : Expr) (lo hi : Nat) : TermElabM Name := do
  let node := Lean.mkConst (nodeName root `formula lo hi)
  let name := nodeName root `check lo hi
  let value ← if hi - lo ≤ tileWidth then
      pure (mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    else do
      let mid := lo + (hi - lo) / 2
      let l ← checkTree root p lo mid
      let r ← checkTree root p mid hi
      pure (mkApp5 (Lean.mkConst ``all_and_of) p (Lean.mkConst (nodeName root `formula lo mid))
        (Lean.mkConst (nodeName root `formula mid hi)) (Lean.mkConst l) (Lean.mkConst r))
  addDecl <| .thmDecl { name, levelParams := [], type := allTrue node p, value }
  return name

/-- `rup_core_check root SIZE name p` proves `name : root.cnf.all p = true`
(the core has `SIZE` clauses). -/
elab "rup_core_check " root:ident size:num name:ident p:term : command =>
  liftTermElabM do
    let root := root.getId
    let pe ← elabTerm p (some (← mkArrow (Lean.mkConst ``Sat.Clause) (Lean.mkConst ``Bool)))
    synthesizeSyntheticMVarsNoPostponing
    let pe ← instantiateMVars pe
    if pe.hasMVar then throwError "checker term has metavariables"
    let top ← checkTree root pe 0 size.getNat
    addDecl <| .thmDecl {
      name := (← getCurrNamespace) ++ name.getId, levelParams := [],
      type := allTrue (Lean.mkConst (root ++ `cnf)) pe, value := Lean.mkConst top }

end LatinGap.SmallCheck
