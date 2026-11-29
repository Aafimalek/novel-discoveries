import C14DirectBind
import C14RawBand08

open Lean Elab Command Term

namespace Euler.C14.Production
open Euler.C14.IndexedDraft

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private partial def balanceTail (items : Array Expr) (lo hi : Nat) : Expr :=
  if hi == lo + 1 then items[lo]! else
    let mid := lo + (hi - lo) / 2
    mkAppN (Lean.mkConst ``compose) #[
      Lean.mkConst ``archivedGlobalCore, Lean.mkConst ``rowAt,
      mkNatLit (9453 + lo), mkNatLit (9453 + mid), mkNatLit (9453 + hi),
      balanceTail items lo mid, balanceTail items mid hi]

elab "bind_archived_tail " lrat:term:max : command =>
  liftTermElabM do
    let cert ← unsafe evalTerm String (Lean.mkConst ``String) lrat
    let .success _ steps := Mathlib.Tactic.Sat.Parser.parseLRAT ⟨_, cert.startPos⟩
      | throwError "LRAT parser rejected input"
    let mut pastPrefix := false
    let mut proofs : Array Expr := #[]
    for step in steps do
      match step with
      | .del _ => pure ()
      | .add id _ _ =>
        if !pastPrefix then
          if id == 11673 then pastPrefix := true
        else
          let slot := 9453 + proofs.size
          let previous := Name.num (``ordered11673 ++ `lemmas) id
          let claim := Name.num `Euler.C14.Production.directTailSlot slot
          let row := mkApp (Lean.mkConst ``rowAt) (mkNatLit slot)
          let expected := mkApp2 (Lean.mkConst ``Sat.Fmla.proof) (Lean.mkConst ``archivedGlobalCore) row
          addDecl <| .thmDecl {
            name := claim, levelParams := [], type := expected,
            value := mkApp2 (Lean.mkConst ``transportDirect) row (Lean.mkConst previous)
          }
          proofs := proofs.push (mkApp2 (Lean.mkConst ``directSingleton) (mkNatLit slot) (Lean.mkConst claim))
          if id == 13023 then break
    unless proofs.size == 1024 do
      throwError "expected the first eight tail bands"
    for (suffix, count) in [("exactArchiveThrough9837", 384), ("exactArchiveThrough10477", 1024)] do
      let name := Name.str `Euler.C14.Production suffix
      let ty := mkAppN (Lean.mkConst ``GoodBelow) #[
        Lean.mkConst ``archivedGlobalCore, Lean.mkConst ``rowAt, mkNatLit (9453 + count)]
      let value := mkApp (balanceTail proofs 0 count) (Lean.mkConst ``exactArchiveThrough9453)
      addDecl <| .thmDecl {name, levelParams := [], type := ty, value}

bind_archived_tail (include_str "1.lrat")

#print axioms Euler.C14.Production.exactArchiveThrough9837
#print axioms Euler.C14.Production.exactArchiveThrough10477

end Euler.C14.Production
