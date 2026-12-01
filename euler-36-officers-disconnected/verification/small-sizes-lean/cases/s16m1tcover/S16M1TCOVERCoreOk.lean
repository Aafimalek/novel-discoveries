import S16M1TCOVERProofCore
import SmallAllThr
import SmallCheck

namespace Euler.Small.S16M1TCOVER

/-- The cube of case `s16m1tcover` (its units are assumptions of the case formula). -/
def cube : List Sat.Literal := []

/-- Valid lemma clauses: negated cubes of the cases imported by `S16M1TCOVERLinked`. -/
def lemmas : List (List Sat.Literal) :=
  [([Sat.Literal.pos 1621].map Sat.Literal.negate),
    ([Sat.Literal.neg 1621, Sat.Literal.pos 1518, Sat.Literal.neg 1519].map Sat.Literal.negate),
    ([Sat.Literal.neg 1621, Sat.Literal.pos 1519, Sat.Literal.pos 1545].map Sat.Literal.negate),
    ([Sat.Literal.neg 1621, Sat.Literal.pos 1520, Sat.Literal.neg 1521, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1554, Sat.Literal.neg 1555].map Sat.Literal.negate),
    ([Sat.Literal.neg 1621, Sat.Literal.pos 1520, Sat.Literal.neg 1521, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1555, Sat.Literal.pos 1581].map Sat.Literal.negate),
    ([Sat.Literal.neg 1621, Sat.Literal.pos 1520, Sat.Literal.neg 1521, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1556, Sat.Literal.neg 1557, Sat.Literal.pos 1562, Sat.Literal.neg 1563, Sat.Literal.pos 1568, Sat.Literal.neg 1569, Sat.Literal.pos 1574, Sat.Literal.neg 1575, Sat.Literal.pos 1580, Sat.Literal.neg 1581, Sat.Literal.pos 1590, Sat.Literal.neg 1591].map Sat.Literal.negate),
    ([Sat.Literal.neg 1621, Sat.Literal.pos 1520, Sat.Literal.neg 1521, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1556, Sat.Literal.neg 1557, Sat.Literal.pos 1562, Sat.Literal.neg 1563, Sat.Literal.pos 1568, Sat.Literal.neg 1569, Sat.Literal.pos 1574, Sat.Literal.neg 1575, Sat.Literal.pos 1580, Sat.Literal.neg 1581, Sat.Literal.pos 1591, Sat.Literal.pos 1617].map Sat.Literal.negate),
    ([Sat.Literal.neg 1621, Sat.Literal.pos 1520, Sat.Literal.neg 1521, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1556, Sat.Literal.neg 1557, Sat.Literal.pos 1562, Sat.Literal.neg 1563, Sat.Literal.pos 1568, Sat.Literal.neg 1569, Sat.Literal.pos 1574, Sat.Literal.neg 1575, Sat.Literal.pos 1580, Sat.Literal.neg 1581, Sat.Literal.pos 1592, Sat.Literal.neg 1593, Sat.Literal.pos 1598, Sat.Literal.neg 1599, Sat.Literal.pos 1604, Sat.Literal.neg 1605, Sat.Literal.pos 1610, Sat.Literal.neg 1611, Sat.Literal.pos 1616, Sat.Literal.neg 1617].map Sat.Literal.negate)]

/-- The clause checker of case `s16m1tcover`. -/
def chk (c : List Sat.Literal) : Bool :=
  (LatinGap.Small.okClauseCT 16 c || lemmas.any (LatinGap.Small.clEqb c)) || LatinGap.Small.unitOf cube c

-- Every clause of the refuted core passes the checker.
rup_core_check Euler.Small.S16M1TCOVER.core 4915 coreOk Euler.Small.S16M1TCOVER.chk

end Euler.Small.S16M1TCOVER

#print axioms Euler.Small.S16M1TCOVER.coreOk
