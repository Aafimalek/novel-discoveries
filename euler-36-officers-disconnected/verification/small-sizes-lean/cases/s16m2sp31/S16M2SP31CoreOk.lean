import S16M2SP31ProofCore
import SmallAnchorSym
import SmallCheck

namespace Euler.Small.S16M2SP31

/-- The cube of case `s16m2sp31` (its units are assumptions of the case formula). -/
def cube : List Sat.Literal := [Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1525, Sat.Literal.neg 1526, Sat.Literal.pos 1531, Sat.Literal.neg 1532, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1546, Sat.Literal.neg 1547]

/-- Valid lemma clauses: negated cubes of the cases imported by `S16M2SP31Linked`. -/
def lemmas : List (List Sat.Literal) :=
  []

/-- The clause checker of case `s16m2sp31`. -/
def chk (c : List Sat.Literal) : Bool :=
  (LatinGap.Small.okClauseS 16 c || lemmas.any (LatinGap.Small.clEqb c)) || LatinGap.Small.unitOf cube c

-- Every clause of the refuted core passes the checker.
rup_core_check Euler.Small.S16M2SP31.core 29245 coreOk Euler.Small.S16M2SP31.chk

end Euler.Small.S16M2SP31

#print axioms Euler.Small.S16M2SP31.coreOk
