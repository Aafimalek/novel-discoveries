import S16M2T4ProofCore
import SmallAllThr
import SmallCheck

namespace Euler.Small.S16M2T4

/-- The cube of case `s16m2t4` (its units are assumptions of the case formula). -/
def cube : List Sat.Literal := [Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1525, Sat.Literal.neg 1526, Sat.Literal.pos 1531, Sat.Literal.neg 1532, Sat.Literal.pos 1537, Sat.Literal.neg 1538, Sat.Literal.pos 1547]

/-- Valid lemma clauses: negated cubes of the cases imported by `S16M2T4Linked`. -/
def lemmas : List (List Sat.Literal) :=
  []

/-- The clause checker of case `s16m2t4`. -/
def chk (c : List Sat.Literal) : Bool :=
  (LatinGap.Small.okClauseMHT 16 c || lemmas.any (LatinGap.Small.clEqb c)) || LatinGap.Small.unitOf cube c

-- Every clause of the refuted core passes the checker.
rup_core_check Euler.Small.S16M2T4.core 13285 coreOk Euler.Small.S16M2T4.chk

end Euler.Small.S16M2T4

#print axioms Euler.Small.S16M2T4.coreOk
