import NumberedCNF

namespace ES33.ExternalInput

open ES33.Numbering

/-- One-space words. Empty words are retained and rejected by the lexer. -/
private def words (line : List UInt8) : List (List UInt8) :=
  match line.foldl (fun (acc : List (List UInt8) × List UInt8) byte =>
    if byte = 32 then (acc.2.reverse :: acc.1, []) else (acc.1, byte :: acc.2)) ([], []) with
  | (rev, w) => (w.reverse :: rev).reverse

private def decimal (digits : List UInt8) : Option Nat := do
  match digits with
  | [] => none
  | 48 :: _ :: _ => none
  | _ =>
    digits.foldlM (fun value byte =>
      let code := byte.toNat
      if 48 ≤ code ∧ code ≤ 57 then some (10 * value + (code - 48)) else none) 0

private def integer (word : List UInt8) : Option Int := do
  match word with
  | 45 :: digits =>
    let magnitude ← decimal digits
    if magnitude = 0 then none else some (-(Int.ofNat magnitude))
  | _ => Int.ofNat <$> decimal word

structure Document where
  vars : Nat
  rowCount : Nat
  rows : NumberedCNF

private inductive FileState
  | header (revLine : List UInt8)
  | body (vars count seen : Nat) (revRows : NumberedCNF) (revLine : List UInt8)

private def advance (state : FileState) (byte : UInt8) : Option FileState := do
  match state with
  | .header revLine =>
    if byte ≠ 10 then return .header (byte :: revLine)
    else
      match words revLine.reverse with
      | [[112], [99, 110, 102], v, m] =>
        return .body (← decimal v) (← decimal m) 0 [] []
      | _ => none
  | .body vars count seen revRows revLine =>
    if byte ≠ 10 then return .body vars count seen revRows (byte :: revLine)
    else if seen ≥ count then none
    else
      let tokens ← (words revLine.reverse).mapM integer
      let clause ← parseTokenRow vars tokens
      return .body vars count (seen + 1) (clause :: revRows) []

private def finish : FileState → Option Document
  | .body vars count seen revRows [] =>
    if seen = count then some ⟨vars, count, revRows.reverse⟩ else none
  | _ => none

/-- Strict canonical DIMACS through the final LF. A zero-clause file ends
at the header LF. Empty clauses are represented by the body line `0`. -/
def parse (bytes : List UInt8) : Option Document :=
  (bytes.foldlM advance (.header [])).bind finish

private def feedChunks (state : FileState) : List (List UInt8) → Option FileState
  | [] => some state
  | chunk :: chunks =>
    (chunk.foldlM advance state).bind (fun next => feedChunks next chunks)

def parseChunks (chunks : List (List UInt8)) : Option Document :=
  (feedChunks (.header []) chunks).bind finish

private theorem feedChunks_eq (state : FileState) (chunks : List (List UInt8)) :
    feedChunks state chunks = chunks.flatten.foldlM advance state := by
  induction chunks generalizing state with
  | nil => rfl
  | cons chunk chunks ih =>
    rw [List.flatten_cons, List.foldlM_append]
    change (chunk.foldlM advance state).bind _ = (chunk.foldlM advance state).bind _
    simp only [ih]

/-- Fixed or arbitrary raw byte chunks give exactly the same parse,
including failure, as the undivided solver input. -/
theorem parseChunks_eq_parse (chunks : List (List UInt8)) :
    parseChunks chunks = parse chunks.flatten := by
  simp only [parseChunks, parse, feedChunks_eq]

/-- The IO frontend feeds binary file bytes directly to `parse`. -/
def load (path : System.FilePath) : IO (Option Document) := do
  let bytes ← IO.FS.readBinFile path
  return parse bytes.data.toList

#print axioms parseChunks_eq_parse

end ES33.ExternalInput
