import S16M1TIAProofCore
import SmallAllThr
import SmallCheck

namespace Euler.Small.S16M1TIA

/-- The cube of case `s16m1tiA` (its units are assumptions of the case formula). -/
def cube : List Sat.Literal := [Sat.Literal.neg 1621, Sat.Literal.pos 1518, Sat.Literal.neg 1519]

/-- Valid lemma clauses: negated cubes of the cases imported by `S16M1TIALinked`. -/
def lemmas : List (List Sat.Literal) :=
  []

/-- The clause checker of case `s16m1tiA`. -/
def chk (c : List Sat.Literal) : Bool :=
  (LatinGap.Small.okClauseCT 16 c || lemmas.any (LatinGap.Small.clEqb c)) || LatinGap.Small.unitOf cube c

-- Every clause of the refuted core passes the checker.
rup_core_check Euler.Small.S16M1TIA.core 195 coreOk Euler.Small.S16M1TIA.chk

end Euler.Small.S16M1TIA

#print axioms Euler.Small.S16M1TIA.coreOk
