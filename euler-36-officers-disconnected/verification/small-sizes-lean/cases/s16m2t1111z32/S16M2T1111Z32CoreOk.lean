import S16M2T1111Z32ProofCore
import SmallAllThr
import SmallCheck

namespace Euler.Small.S16M2T1111Z32

/-- The cube of case `s16m2t1111z32` (its units are assumptions of the case formula). -/
def cube : List Sat.Literal := [Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1549, Sat.Literal.neg 1550, Sat.Literal.pos 1555, Sat.Literal.neg 1556, Sat.Literal.pos 1585, Sat.Literal.neg 1586, Sat.Literal.pos 1591, Sat.Literal.neg 1592, Sat.Literal.pos 1622, Sat.Literal.neg 1623, Sat.Literal.pos 1627, Sat.Literal.neg 1628]

/-- Valid lemma clauses: negated cubes of the cases imported by `S16M2T1111Z32Linked`. -/
def lemmas : List (List Sat.Literal) :=
  []

/-- The clause checker of case `s16m2t1111z32`. -/
def chk (c : List Sat.Literal) : Bool :=
  (LatinGap.Small.okClauseMHT 16 c || lemmas.any (LatinGap.Small.clEqb c)) || LatinGap.Small.unitOf cube c

-- Every clause of the refuted core passes the checker.
rup_core_check Euler.Small.S16M2T1111Z32.core 6157 coreOk Euler.Small.S16M2T1111Z32.chk

end Euler.Small.S16M2T1111Z32

#print axioms Euler.Small.S16M2T1111Z32.coreOk
