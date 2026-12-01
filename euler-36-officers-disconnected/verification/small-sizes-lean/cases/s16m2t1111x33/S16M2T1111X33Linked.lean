import S16M2T1111X33KernelTerminal
import S16M2T1111X33CoreOk

/-! Case `s16m2t1111x33`: size 16, minimum frequency 2, cube `1520,-1521,1527,-1528,1533,-1534,1539,-1540,1545,-1546,1551,-1552,1557,-1558`. -/

namespace LatinGap.Small.S16M2T1111X33

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidM 16 Euler.Small.S16M2T1111X33.lemmas :=
  trivial

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidM 16 (Euler.Small.S16M2T1111X33.cube.map Sat.Literal.negate) :=
  validM_of_cube (validM_of_lemmas (LatinGap.Small.valid_okClauseMHT (N := 16)) Euler.Small.S16M2T1111X33.lemmas lemmasValid.mem) Euler.Small.S16M2T1111X33.cube _
    Euler.Small.S16M2T1111X33.coreUnsat Euler.Small.S16M2T1111X33.coreOk

end LatinGap.Small.S16M2T1111X33

#print axioms LatinGap.Small.S16M2T1111X33.valid
