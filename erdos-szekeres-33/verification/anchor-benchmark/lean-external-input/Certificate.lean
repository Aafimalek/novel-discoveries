import TargetInput
import Std.Data.HashMap.Basic
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

namespace ES33.ExternalInput

open ES33.Numbering
open Std.Tactic.BVDecide.LRAT

private def toCheckerLiteral (l : Int) : Option (Nat × Bool) :=
  if l = 0 then none else some (l.natAbs - 1, decide (0 < l))

private def toCheckerClause (row : List Int) : Std.Sat.CNF.Clause Nat :=
  .ofLiterals (row.filterMap toCheckerLiteral)

/-- DIMACS variable k is checker variable k - 1. Preserve all row
positions and literal order so the original certificate IDs still apply. -/
def toCheckerCNF (rows : NumberedCNF) : Std.Sat.CNF Nat :=
  ⟨(rows.map toCheckerClause).toArray⟩

private theorem sat_toCheckerCNF {a : Nat → Bool} {rows : NumberedCNF}
    (sat : NumberedSatisfies a rows) :
    (toCheckerCNF rows).Sat (fun k => a (k + 1)) := by
  apply Std.Sat.CNF.sat_of_all_mem_sat
  intro clause hm
  change clause ∈ (rows.map toCheckerClause).toArray at hm
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp (by simpa using hm)
  obtain ⟨l, hl, hn, hs⟩ := sat row hr
  have hpos : 0 < l.natAbs := by
    exact Nat.pos_of_ne_zero (fun h => hn (Int.natAbs_eq_zero.mp h))
  apply Std.Sat.CNF.Clause.sat_of_mem_of_eq (lit := (l.natAbs - 1, decide (0 < l)))
  · change _ ∈ (toCheckerClause row).literals
    rw [toCheckerClause, Std.Sat.CNF.Clause.literals_ofLiterals, List.mem_filterMap]
    exact ⟨l, hl, by simp [toCheckerLiteral, hn]⟩
  · simp only [Nat.sub_add_cancel hpos]
    exact hs

theorem certificate_sound {rows : NumberedCNF} {proof : Array IntAction}
    (verified : check proof (toCheckerCNF rows) = true) :
    ¬ ∃ a, NumberedSatisfies a rows := by
  rintro ⟨a, sat⟩
  exact (Std.Sat.CNF.unsat_iff_not_sat.mp (check_sound _ _ verified)) _ (sat_toCheckerCNF sat)

private def resolveId (initial : Nat) (learned : Std.HashMap Nat Nat) (id : Nat) :
    Except String Nat :=
  if 0 < id ∧ id ≤ initial then .ok id
  else
    match learned[id]? with
    | some index => .ok index
    | none => .error s!"unknown LRAT clause ID {id}"

/-- The standard checker stores learned clauses consecutively. Give its
storage IDs to all references in a gapped external LRAT trace. -/
def denseProof (initial : Nat) (actions : Array IntAction) : Except String (Array IntAction) := do
  let mut learned : Std.HashMap Nat Nat := ∅
  let mut next := initial + 1
  let mut out := Array.emptyWithCapacity actions.size
  for step in actions do
    let resolve := resolveId initial learned
    match step with
    | .addEmpty _ hints =>
      return out.push (.addEmpty next (← hints.mapM resolve))
    | .addRup id clause hints =>
      if id ≤ initial || learned.contains id then throw s!"reused LRAT clause ID {id}"
      out := out.push (.addRup next clause (← hints.mapM resolve))
      learned := learned.insert id next
      next := next + 1
    | .addRat id clause pivot rup rat =>
      if id ≤ initial || learned.contains id then throw s!"reused LRAT clause ID {id}"
      let rat ← rat.mapM fun (id, hints) => do return (← resolve id, ← hints.mapM resolve)
      out := out.push (.addRat next clause pivot (← rup.mapM resolve) rat)
      learned := learned.insert id next
      next := next + 1
    | .del ids => out := out.push (.del (← ids.mapM resolve))
  return out

def checkDocumentProof (d : Document) (actions : Array IntAction) : Except String Bool :=
  (denseProof d.rows.length actions).map (fun proof => check proof (toCheckerCNF d.rows))

theorem checkDocumentProof_sound {d : Document} {actions : Array IntAction}
    (verified : checkDocumentProof d actions = .ok true) :
    ¬ ∃ a, NumberedSatisfies a d.rows := by
  unfold checkDocumentProof at verified
  cases h : denseProof d.rows.length actions with
  | error e => simp [h, Except.map] at verified
  | ok p =>
    apply certificate_sound (proof := p)
    simpa [h, Except.map] using verified

/-- Binary-file replay uses exactly the rows returned by the target loader. -/
def verifyCertificate32 (cnf proof : System.FilePath) : IO (Except String Bool) := do
  let some d ← loadTarget32 cnf | return .error "target input rejected"
  let actions ← IO.FS.readBinFile proof
  return (parseLRATProof actions).bind (checkDocumentProof d)

#print axioms certificate_sound
#print axioms checkDocumentProof_sound

end ES33.ExternalInput
