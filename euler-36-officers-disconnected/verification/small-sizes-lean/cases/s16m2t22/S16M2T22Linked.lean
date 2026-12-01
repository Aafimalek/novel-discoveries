import S16M2T22KernelTerminal
import S16M2T22CoreOk

/-! Case `s16m2t22`: size 16, minimum frequency 2, cube `1520,-1521,1526,-1527,1532,-1533,1540,-1541,1546,-1547`. -/

namespace LatinGap.Small.S16M2T22

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidM 16 Euler.Small.S16M2T22.lemmas :=
  trivial

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidM 16 (Euler.Small.S16M2T22.cube.map Sat.Literal.negate) :=
  validM_of_cube (validM_of_lemmas (LatinGap.Small.valid_okClauseMHT (N := 16)) Euler.Small.S16M2T22.lemmas lemmasValid.mem) Euler.Small.S16M2T22.cube _
    Euler.Small.S16M2T22.coreUnsat Euler.Small.S16M2T22.coreOk

end LatinGap.Small.S16M2T22

#print axioms LatinGap.Small.S16M2T22.valid
