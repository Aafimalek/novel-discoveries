import S16M2TCOVERProofCore
import SmallAllThr
import SmallCheck

namespace Euler.Small.S16M2TCOVER

/-- The cube of case `s16m2tcover` (its units are assumptions of the case formula). -/
def cube : List Sat.Literal := []

/-- Valid lemma clauses: negated cubes of the cases imported by `S16M2TCOVERLinked`. -/
def lemmas : List (List Sat.Literal) :=
  [([Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1549, Sat.Literal.neg 1550, Sat.Literal.pos 1555, Sat.Literal.neg 1556, Sat.Literal.pos 1585, Sat.Literal.neg 1586, Sat.Literal.pos 1591, Sat.Literal.neg 1592, Sat.Literal.pos 1622, Sat.Literal.neg 1623, Sat.Literal.pos 1628, Sat.Literal.neg 1629].map Sat.Literal.negate),
    ([Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1525, Sat.Literal.neg 1526, Sat.Literal.pos 1531, Sat.Literal.neg 1532, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1546, Sat.Literal.neg 1547].map Sat.Literal.negate),
    ([Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1525, Sat.Literal.neg 1526, Sat.Literal.pos 1531, Sat.Literal.neg 1532, Sat.Literal.pos 1537, Sat.Literal.neg 1538, Sat.Literal.pos 1547].map Sat.Literal.negate),
    ([Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1549, Sat.Literal.neg 1550, Sat.Literal.pos 1556, Sat.Literal.neg 1557].map Sat.Literal.negate),
    ([Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1549, Sat.Literal.neg 1550, Sat.Literal.pos 1555, Sat.Literal.neg 1556, Sat.Literal.pos 1586, Sat.Literal.neg 1587, Sat.Literal.pos 1592, Sat.Literal.neg 1593].map Sat.Literal.negate),
    ([Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1549, Sat.Literal.neg 1550, Sat.Literal.pos 1555, Sat.Literal.neg 1556, Sat.Literal.pos 1585, Sat.Literal.neg 1586, Sat.Literal.pos 1591, Sat.Literal.neg 1592, Sat.Literal.pos 1621, Sat.Literal.neg 1622, Sat.Literal.pos 1627, Sat.Literal.neg 1628].map Sat.Literal.negate),
    ([Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1549, Sat.Literal.neg 1550, Sat.Literal.pos 1555, Sat.Literal.neg 1556, Sat.Literal.pos 1585, Sat.Literal.neg 1586, Sat.Literal.pos 1591, Sat.Literal.neg 1592, Sat.Literal.pos 1622, Sat.Literal.neg 1623, Sat.Literal.pos 1627, Sat.Literal.neg 1628].map Sat.Literal.negate),
    ([Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1525, Sat.Literal.neg 1526, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1545, Sat.Literal.neg 1546].map Sat.Literal.negate),
    ([Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1525, Sat.Literal.neg 1526, Sat.Literal.pos 1531, Sat.Literal.neg 1532, Sat.Literal.pos 1539, Sat.Literal.neg 1540, Sat.Literal.pos 1545, Sat.Literal.neg 1546].map Sat.Literal.negate),
    ([Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1550, Sat.Literal.neg 1551, Sat.Literal.pos 1556, Sat.Literal.neg 1557].map Sat.Literal.negate),
    ([Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1549, Sat.Literal.neg 1550, Sat.Literal.pos 1555, Sat.Literal.neg 1556, Sat.Literal.pos 1585, Sat.Literal.neg 1586, Sat.Literal.pos 1592, Sat.Literal.neg 1593].map Sat.Literal.negate),
    ([Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1549, Sat.Literal.neg 1550, Sat.Literal.pos 1555, Sat.Literal.neg 1556, Sat.Literal.pos 1586, Sat.Literal.neg 1587, Sat.Literal.pos 1591, Sat.Literal.neg 1592].map Sat.Literal.negate),
    ([Sat.Literal.pos 1519, Sat.Literal.neg 1520, Sat.Literal.pos 1526, Sat.Literal.neg 1527, Sat.Literal.pos 1532, Sat.Literal.neg 1533, Sat.Literal.pos 1538, Sat.Literal.neg 1539, Sat.Literal.pos 1544, Sat.Literal.neg 1545, Sat.Literal.pos 1549, Sat.Literal.neg 1550, Sat.Literal.pos 1555, Sat.Literal.neg 1556, Sat.Literal.pos 1585, Sat.Literal.neg 1586, Sat.Literal.pos 1591, Sat.Literal.neg 1592, Sat.Literal.pos 1621, Sat.Literal.neg 1622, Sat.Literal.pos 1628, Sat.Literal.neg 1629].map Sat.Literal.negate)]

/-- The clause checker of case `s16m2tcover`. -/
def chk (c : List Sat.Literal) : Bool :=
  (LatinGap.Small.okClauseMHT 16 c || lemmas.any (LatinGap.Small.clEqb c)) || LatinGap.Small.unitOf cube c

-- Every clause of the refuted core passes the checker.
rup_core_check Euler.Small.S16M2TCOVER.core 963 coreOk Euler.Small.S16M2TCOVER.chk

end Euler.Small.S16M2TCOVER

#print axioms Euler.Small.S16M2TCOVER.coreOk
