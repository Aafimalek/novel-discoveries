import S16M1TBProofCore
import SmallAllThr
import SmallCheck

namespace Euler.Small.S16M1TB

/-- The cube of case `s16m1tb` (its units are assumptions of the case formula). -/
def cube : List Sat.Literal := [Sat.Literal.pos 1621]

/-- Valid lemma clauses: negated cubes of the cases imported by `S16M1TBLinked`. -/
def lemmas : List (List Sat.Literal) :=
  []

/-- The clause checker of case `s16m1tb`. -/
def chk (c : List Sat.Literal) : Bool :=
  (LatinGap.Small.okClauseCT 16 c || lemmas.any (LatinGap.Small.clEqb c)) || LatinGap.Small.unitOf cube c

-- Every clause of the refuted core passes the checker.
rup_core_check Euler.Small.S16M1TB.core 23071 coreOk Euler.Small.S16M1TB.chk

end Euler.Small.S16M1TB

#print axioms Euler.Small.S16M1TB.coreOk
