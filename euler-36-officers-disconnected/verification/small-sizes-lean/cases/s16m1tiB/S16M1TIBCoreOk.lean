import S16M1TIBProofCore
import SmallAllThr
import SmallCheck

namespace Euler.Small.S16M1TIB

/-- The cube of case `s16m1tiB` (its units are assumptions of the case formula). -/
def cube : List Sat.Literal := [Sat.Literal.neg 1621, Sat.Literal.pos 1519, Sat.Literal.pos 1545]

/-- Valid lemma clauses: negated cubes of the cases imported by `S16M1TIBLinked`. -/
def lemmas : List (List Sat.Literal) :=
  []

/-- The clause checker of case `s16m1tiB`. -/
def chk (c : List Sat.Literal) : Bool :=
  (LatinGap.Small.okClauseCT 16 c || lemmas.any (LatinGap.Small.clEqb c)) || LatinGap.Small.unitOf cube c

-- Every clause of the refuted core passes the checker.
rup_core_check Euler.Small.S16M1TIB.core 6071 coreOk Euler.Small.S16M1TIB.chk

end Euler.Small.S16M1TIB

#print axioms Euler.Small.S16M1TIB.coreOk
