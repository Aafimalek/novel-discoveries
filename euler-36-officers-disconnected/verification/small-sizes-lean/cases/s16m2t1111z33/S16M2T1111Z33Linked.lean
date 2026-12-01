import S16M2T1111Z33KernelTerminal
import S16M2T1111Z33CoreOk

/-! Case `s16m2t1111z33`: size 16, minimum frequency 2, cube `1520,-1521,1527,-1528,1533,-1534,1539,-1540,1545,-1546,1550,-1551,1556,-1557,1586,-1587,1592,-1593,1623,-1624,1629,-1630`. -/

namespace LatinGap.Small.S16M2T1111Z33

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidM 16 Euler.Small.S16M2T1111Z33.lemmas :=
  trivial

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidM 16 (Euler.Small.S16M2T1111Z33.cube.map Sat.Literal.negate) :=
  validM_of_cube (validM_of_lemmas (LatinGap.Small.valid_okClauseMHT (N := 16)) Euler.Small.S16M2T1111Z33.lemmas lemmasValid.mem) Euler.Small.S16M2T1111Z33.cube _
    Euler.Small.S16M2T1111Z33.coreUnsat Euler.Small.S16M2T1111Z33.coreOk

end LatinGap.Small.S16M2T1111Z33

#print axioms LatinGap.Small.S16M2T1111Z33.valid
