import S16M1TID2ProofCore
import SmallAllThr
import SmallCheck

namespace Euler.Small.S16M1TID2

/-- The cube of case `s16m1tiD2` (its units are assumptions of the case formula). -/
def cube : List Sat.Literal := [Sat.Literal.neg 1621, Sat.Literal.pos 1520, Sat.Literal.neg 1521, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1556, Sat.Literal.neg 1557, Sat.Literal.pos 1562, Sat.Literal.neg 1563, Sat.Literal.pos 1568, Sat.Literal.neg 1569, Sat.Literal.pos 1574, Sat.Literal.neg 1575, Sat.Literal.pos 1580, Sat.Literal.neg 1581, Sat.Literal.pos 1591, Sat.Literal.pos 1617]

/-- Valid lemma clauses: negated cubes of the cases imported by `S16M1TID2Linked`. -/
def lemmas : List (List Sat.Literal) :=
  []

/-- The clause checker of case `s16m1tiD2`. -/
def chk (c : List Sat.Literal) : Bool :=
  (LatinGap.Small.okClauseCT 16 c || lemmas.any (LatinGap.Small.clEqb c)) || LatinGap.Small.unitOf cube c

-- Every clause of the refuted core passes the checker.
rup_core_check Euler.Small.S16M1TID2.core 1938 coreOk Euler.Small.S16M1TID2.chk

end Euler.Small.S16M1TID2

#print axioms Euler.Small.S16M1TID2.coreOk
