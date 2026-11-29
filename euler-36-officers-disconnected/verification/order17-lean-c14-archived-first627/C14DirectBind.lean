import C14DirectCoreIdentity

open Lean Elab Command Term Meta

namespace Euler.C14.Production
open Euler.C14.IndexedDraft

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem transportDirect (c : Sat.Clause) (h : ordered11673.cnf.proof c) :
    archivedGlobalCore.proof c := directCoreIdentity.symm ▸ h

theorem directSingleton (slot : Nat) (h : archivedGlobalCore.proof (rowAt slot)) :
    Slice archivedGlobalCore rowAt slot (slot + 1) := extend (fun _ => h)

private partial def balanceSteps (items : Array Expr) (lo hi : Nat) : Expr :=
  if hi == lo + 1 then items[lo]! else
    let mid := lo + (hi - lo) / 2
    mkAppN (Lean.mkConst ``compose) #[
      Lean.mkConst ``archivedGlobalCore, Lean.mkConst ``rowAt,
      mkNatLit (8825 + lo), mkNatLit (8825 + mid), mkNatLit (8825 + hi),
      balanceSteps items lo mid, balanceSteps items mid hi]

elab "bind_ordered_prefix " lrat:term:max : command =>
  liftTermElabM do
    let cert ← unsafe evalTerm String (Lean.mkConst ``String) lrat
    let .success _ steps := Mathlib.Tactic.Sat.Parser.parseLRAT ⟨_, cert.startPos⟩
      | throwError "LRAT parser rejected input"
    let mut proofs : Array Expr := #[]
    for step in steps do
      match step with
      | .del _ => pure ()
      | .add id _ _ =>
        let slot := 8825 + proofs.size
        let previous := if id == 11673 then ``ordered11673 else Name.num (``ordered11673 ++ `lemmas) id
        let claim := Name.num `Euler.C14.Production.directSlot slot
        let row := mkApp (Lean.mkConst ``rowAt) (mkNatLit slot)
        let expected := mkApp2 (Lean.mkConst ``Sat.Fmla.proof) (Lean.mkConst ``archivedGlobalCore) row
        addDecl <| .thmDecl {
          name := claim, levelParams := [], type := expected,
          value := mkApp2 (Lean.mkConst ``transportDirect) row (Lean.mkConst previous)
        }
        proofs := proofs.push (mkApp2 (Lean.mkConst ``directSingleton) (mkNatLit slot) (Lean.mkConst claim))
        if id == 11673 then
          break
    unless proofs.size == 628 do
      throwError "expected the first 628 ordered additions"
    for (suffix, count) in [("exactArchiveThrough9452", 627), ("exactArchiveThrough9453", 628)] do
      let name := Name.str `Euler.C14.Production suffix
      let ty := mkAppN (Lean.mkConst ``GoodBelow) #[
        Lean.mkConst ``archivedGlobalCore, Lean.mkConst ``rowAt, mkNatLit (8825 + count)]
      let value := mkApp (balanceSteps proofs 0 count) (Lean.mkConst ``exactSortedArchiveInitial)
      addDecl <| .thmDecl {name, levelParams := [], type := ty, value}

bind_ordered_prefix (include_str "1.lrat")

#print axioms Euler.C14.Production.exactArchiveThrough9452
#print axioms Euler.C14.Production.exactArchiveThrough9453

end Euler.C14.Production
