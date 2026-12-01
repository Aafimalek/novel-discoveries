import S16M2T1111Z23KernelTerminal
import S16M2T1111Z23CoreOk

/-! Case `s16m2t1111z23`: size 16, minimum frequency 2, cube `1520,-1521,1527,-1528,1533,-1534,1539,-1540,1545,-1546,1550,-1551,1556,-1557,1586,-1587,1592,-1593,1622,-1623,1629,-1630`. -/

namespace LatinGap.Small.S16M2T1111Z23

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidM 16 Euler.Small.S16M2T1111Z23.lemmas :=
  trivial

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidM 16 (Euler.Small.S16M2T1111Z23.cube.map Sat.Literal.negate) :=
  validM_of_cube (validM_of_lemmas (LatinGap.Small.valid_okClauseMHT (N := 16)) Euler.Small.S16M2T1111Z23.lemmas lemmasValid.mem) Euler.Small.S16M2T1111Z23.cube _
    Euler.Small.S16M2T1111Z23.coreUnsat Euler.Small.S16M2T1111Z23.coreOk

end LatinGap.Small.S16M2T1111Z23

#print axioms LatinGap.Small.S16M2T1111Z23.valid
