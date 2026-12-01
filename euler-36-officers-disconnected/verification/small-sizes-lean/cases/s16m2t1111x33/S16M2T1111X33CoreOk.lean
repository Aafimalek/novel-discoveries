import S16M2T1111X33ProofCore
import SmallAllThr
import SmallCheck

namespace Euler.Small.S16M2T1111X33

/-- The cube of case `s16m2t1111x33` (its units are assumptions of the case formula). -/
def cube : List Sat.Literal := [Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1550, Sat.Literal.neg 1551, Sat.Literal.pos 1556, Sat.Literal.neg 1557]

/-- Valid lemma clauses: negated cubes of the cases imported by `S16M2T1111X33Linked`. -/
def lemmas : List (List Sat.Literal) :=
  []

/-- The clause checker of case `s16m2t1111x33`. -/
def chk (c : List Sat.Literal) : Bool :=
  (LatinGap.Small.okClauseMHT 16 c || lemmas.any (LatinGap.Small.clEqb c)) || LatinGap.Small.unitOf cube c

-- Every clause of the refuted core passes the checker.
rup_core_check Euler.Small.S16M2T1111X33.core 14184 coreOk Euler.Small.S16M2T1111X33.chk

end Euler.Small.S16M2T1111X33

#print axioms Euler.Small.S16M2T1111X33.coreOk
