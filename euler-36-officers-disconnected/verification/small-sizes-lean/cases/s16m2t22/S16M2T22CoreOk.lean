import S16M2T22ProofCore
import SmallAllThr
import SmallCheck

namespace Euler.Small.S16M2T22

/-- The cube of case `s16m2t22` (its units are assumptions of the case formula). -/
def cube : List Sat.Literal := [Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1525, Sat.Literal.neg 1526, Sat.Literal.pos 1531, Sat.Literal.neg 1532, Sat.Literal.pos 1539, Sat.Literal.neg 1540, Sat.Literal.pos 1545, Sat.Literal.neg 1546]

/-- Valid lemma clauses: negated cubes of the cases imported by `S16M2T22Linked`. -/
def lemmas : List (List Sat.Literal) :=
  []

/-- The clause checker of case `s16m2t22`. -/
def chk (c : List Sat.Literal) : Bool :=
  (LatinGap.Small.okClauseMHT 16 c || lemmas.any (LatinGap.Small.clEqb c)) || LatinGap.Small.unitOf cube c

-- Every clause of the refuted core passes the checker.
rup_core_check Euler.Small.S16M2T22.core 35209 coreOk Euler.Small.S16M2T22.chk

end Euler.Small.S16M2T22

#print axioms Euler.Small.S16M2T22.coreOk
