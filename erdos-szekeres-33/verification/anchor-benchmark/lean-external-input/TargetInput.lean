import ActualCoverage
import CanonicalDimacs
import FastNumbering

namespace ES33.ExternalInput

open ES33.EndpointConcrete ES33.EndpointConcrete.VerificationGoals ES33.Numbering

deriving instance Hashable for EndpointVar

def fastTarget32 : NumberedCNF :=
  fastEncode (dictionary 32 7 6) (typedRows 32 7 7 6)

theorem fastTarget32_eq_compile :
    fastTarget32 = compile (dictionary 32 7 6) (typedRows 32 7 7 6) target32_covered :=
  fastEncode_eq_compile _ _ target32_covered

/-- Compare exact signed literal lists, with clause and literal order intact. -/
def isTarget32 (d : Document) : Bool :=
  d.vars == 37365 && d.rowCount == 474144 && d.rows == fastTarget32

theorem isTarget32_sound (d : Document) (accepts : isTarget32 d = true) :
    d.vars = 37365 ∧ d.rowCount = 474144 ∧
    d.rows = compile (dictionary 32 7 6) (typedRows 32 7 7 6) target32_covered := by
  simp only [isTarget32, Bool.and_eq_true, beq_iff_eq] at accepts
  exact ⟨accepts.1.1, accepts.1.2, accepts.2.trans fastTarget32_eq_compile⟩

/-- Returns the very parsed document a certificate checker should consume. -/
def requireTarget32 (d : Document) : Option Document :=
  if isTarget32 d then some d else none

def parseTarget32 (bytes : List UInt8) : Option Document :=
  (parse bytes).bind requireTarget32

theorem parseTarget32_sound {bytes : List UInt8} {d : Document}
    (accepts : parseTarget32 bytes = some d) :
    parse bytes = some d ∧ d.vars = 37365 ∧ d.rowCount = 474144 ∧
    d.rows = compile (dictionary 32 7 6) (typedRows 32 7 7 6) target32_covered := by
  unfold parseTarget32 at accepts
  cases h : parse bytes with
  | none => simp [h] at accepts
  | some loaded =>
    rw [h] at accepts
    simp only [Option.bind_some, requireTarget32] at accepts
    split at accepts
    · next pass =>
      cases accepts
      exact ⟨rfl, isTarget32_sound _ pass⟩
    · contradiction

/-- Exact same parser and validator exposed as a binary-file loader. -/
def loadTarget32 (path : System.FilePath) : IO (Option Document) := do
  return (← load path).bind requireTarget32

#print axioms fastTarget32_eq_compile
#print axioms isTarget32_sound
#print axioms parseTarget32_sound

end ES33.ExternalInput
