import S16M2T31KernelTerminal
import S16M2T31CoreOk

/-! Case `s16m2t31`: size 16, minimum frequency 2, cube `1520,-1521,1526,-1527,1532,-1533,1539,-1540,1547,-1548`. -/

namespace LatinGap.Small.S16M2T31

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidM 16 Euler.Small.S16M2T31.lemmas :=
  trivial

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidM 16 (Euler.Small.S16M2T31.cube.map Sat.Literal.negate) :=
  validM_of_cube (validM_of_lemmas (LatinGap.Small.valid_okClauseMHT (N := 16)) Euler.Small.S16M2T31.lemmas lemmasValid.mem) Euler.Small.S16M2T31.cube _
    Euler.Small.S16M2T31.coreUnsat Euler.Small.S16M2T31.coreOk

end LatinGap.Small.S16M2T31

#print axioms LatinGap.Small.S16M2T31.valid
