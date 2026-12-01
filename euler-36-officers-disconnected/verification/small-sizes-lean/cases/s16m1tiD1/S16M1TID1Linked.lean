import S16M1TID1KernelTerminal
import S16M1TID1CoreOk

/-! Case `s16m1tiD1`: size 16, minimum frequency 1, cube `-1622,1521,-1522,1527,-1528,1533,-1534,1539,-1540,1545,-1546,1557,-1558,1563,-1564,1569,-1570,1575,-1576,1581,-1582,1591,-1592`. -/

namespace LatinGap.Small.S16M1TID1

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidC 16 Euler.Small.S16M1TID1.lemmas :=
  trivial

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidC 16 (Euler.Small.S16M1TID1.cube.map Sat.Literal.negate) :=
  validC_of_cube (validC_of_lemmas (LatinGap.Small.valid_okClauseCT (N := 16)) Euler.Small.S16M1TID1.lemmas lemmasValid.mem) Euler.Small.S16M1TID1.cube _
    Euler.Small.S16M1TID1.coreUnsat Euler.Small.S16M1TID1.coreOk

end LatinGap.Small.S16M1TID1

#print axioms LatinGap.Small.S16M1TID1.valid
