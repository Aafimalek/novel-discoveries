import S16M2T4KernelTerminal
import S16M2T4CoreOk

/-! Case `s16m2t4`: size 16, minimum frequency 2, cube `1520,-1521,1526,-1527,1532,-1533,1538,-1539,1548`. -/

namespace LatinGap.Small.S16M2T4

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidM 16 Euler.Small.S16M2T4.lemmas :=
  trivial

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidM 16 (Euler.Small.S16M2T4.cube.map Sat.Literal.negate) :=
  validM_of_cube (validM_of_lemmas (LatinGap.Small.valid_okClauseMHT (N := 16)) Euler.Small.S16M2T4.lemmas lemmasValid.mem) Euler.Small.S16M2T4.cube _
    Euler.Small.S16M2T4.coreUnsat Euler.Small.S16M2T4.coreOk

end LatinGap.Small.S16M2T4

#print axioms LatinGap.Small.S16M2T4.valid
