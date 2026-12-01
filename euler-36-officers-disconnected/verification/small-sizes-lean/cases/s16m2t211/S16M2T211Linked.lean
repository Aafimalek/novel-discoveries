import S16M2T211KernelTerminal
import S16M2T211CoreOk

/-! Case `s16m2t211`: size 16, minimum frequency 2, cube `1520,-1521,1526,-1527,1533,-1534,1539,-1540,1546,-1547`. -/

namespace LatinGap.Small.S16M2T211

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidM 16 Euler.Small.S16M2T211.lemmas :=
  trivial

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidM 16 (Euler.Small.S16M2T211.cube.map Sat.Literal.negate) :=
  validM_of_cube (validM_of_lemmas (LatinGap.Small.valid_okClauseMHT (N := 16)) Euler.Small.S16M2T211.lemmas lemmasValid.mem) Euler.Small.S16M2T211.cube _
    Euler.Small.S16M2T211.coreUnsat Euler.Small.S16M2T211.coreOk

end LatinGap.Small.S16M2T211

#print axioms LatinGap.Small.S16M2T211.valid
