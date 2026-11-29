import FastRupDriver

open Lean Elab Command Term
open Mathlib.Tactic.Sat

namespace Euler.ParallelBand

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Entails (base target : Sat.Fmla) : Prop :=
  ∀ v : Sat.Valuation, v.satisfies_fmla base → v.satisfies_fmla target

theorem entails_one (base : Sat.Fmla) (clause : Sat.Clause)
    (h : base.proof clause) : Entails base (.one clause) := by
  intro v hv
  constructor
  intro c hc
  have eq : c = clause := by simpa [Sat.Fmla.one] using hc
  subst c
  exact h v hv

theorem entails_and (base left right : Sat.Fmla)
    (hl : Entails base left) (hr : Entails base right) : Entails base (left.and right) := by
  intro v hv
  constructor
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact (hl v hv).prop c h
  · exact (hr v hv).prop c h

theorem proof_trans (base target : Sat.Fmla) (clause : Sat.Clause)
    (h : Entails base target) (hc : target.proof clause) : base.proof clause :=
  fun v hv => hc v (h v hv)

private def nodeName (root family : Name) (lo hi : Nat) : Name :=
  Name.num (Name.num (root ++ family) lo) hi

private def entailsExpr (base target : Expr) : Expr :=
  mkApp2 (Lean.mkConst ``Entails) base target

private def proofOf (base clause : Expr) : Expr :=
  mkApp2 (Lean.mkConst ``Sat.Fmla.proof) base clause

private def declareProof (name : Name) (type proof : Expr) : TermElabM Expr := do
  addDecl <| .thmDecl { name, levelParams := [], type, value := proof }
  return Lean.mkConst name

private def readMapped (input : Syntax) : TermElabM (Array (Nat × Array Int × Nat)) := do
  let bytes ← unsafe evalTerm String (Lean.mkConst ``String) input
  let .success _ rows := Parser.parseLRAT ⟨_, bytes.startPos⟩
    | throwError "interface parser rejected input"
  let mut parsed := #[]
  for row in rows do
    let .add id lits #[source] := row | throwError "expected exactly one source row per interface row"
    if source <= 0 then throwError "nonpositive source row"
    parsed := parsed.push (id, lits, source.toNat)
  return parsed

-- Match the balanced tree with 32-row inline leaves built by rup_core.
private partial def semanticTree (bandName : Name) (core : Expr) (rows : Array (Expr × Expr))
    (lo hi : Nat) (declare : Bool) : TermElabM (Expr × Expr) := do
  let (result, proof) ← if hi - lo == 1 then
    let (clause, proof) := rows[lo]!
    pure (mkApp (Lean.mkConst ``Sat.Fmla.one) clause,
      mkApp3 (Lean.mkConst ``entails_one) core clause proof)
  else do
    let mid := lo + (hi - lo) / 2
    let tiled := hi - lo > 32
    let (left, lp) ← semanticTree bandName core rows lo mid tiled
    let (right, rp) ← semanticTree bandName core rows mid hi tiled
    pure (mkApp2 (Lean.mkConst ``Sat.Fmla.and) left right,
      mkApp5 (Lean.mkConst ``entails_and) core left right lp rp)
  if declare then
    let node := Lean.mkConst (nodeName bandName `formula lo hi)
    let ref ← declareProof (nodeName bandName `transfer lo hi) (entailsExpr core node) proof
    return (node, ref)
  return (result, proof)

/-- Check that the original core entails the local seed formula, then export only crossing rows. -/
elab "rup_link_band " origin:ident band:ident originals:num seeds:term:max exports:term:max :
    command =>
  liftTermElabM do
    let root := origin.getId
    let bandName := band.getId
    let base := Lean.mkConst (root ++ `cnf)
    let target := Lean.mkConst (bandName ++ `cnf)
    let mut rows := #[]
    for (id, lits, source) in ← readMapped seeds do
      if id ≠ rows.size + 1 then throwError "unexpected local seed position {id}"
      let family := if source ≤ originals.getNat then `inputs else `learned
      let proof := Lean.mkConst (Name.num (root ++ family) source)
      rows := rows.push (buildClause lits, proof)
    if rows.isEmpty then throwError "expected at least one seed clause"
    let (_, proof) ← semanticTree bandName base rows 0 rows.size true
    let transfer ← declareProof (bandName ++ `liftSeeds) (entailsExpr base target) proof
    for (raw, lits, dense) in ← readMapped exports do
      let clause := buildClause lits
      let localProof := Lean.mkConst (Name.num (bandName ++ `learned) dense)
      let proof := mkApp5 (Lean.mkConst ``proof_trans) base target clause transfer localProof
      discard <| declareProof (Name.num (root ++ `learned) raw) (proofOf base clause) proof

elab "rup_publish_clause " origin:ident raw:num endpoint:ident : command =>
  liftTermElabM do
    let proof := Lean.mkConst (Name.num (origin.getId ++ `learned) raw.getNat)
    let type ← Lean.Meta.inferType proof
    discard <| declareProof ((← getCurrNamespace) ++ endpoint.getId) type proof

end Euler.ParallelBand
