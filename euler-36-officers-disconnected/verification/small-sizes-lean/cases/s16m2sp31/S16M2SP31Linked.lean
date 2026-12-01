import S16M2SP31KernelTerminal
import S16M2SP31CoreOk

/-! Case `s16m2sp31`: size 16, minimum frequency 2, cube `1520,-1521,1526,-1527,1532,-1533,1539,-1540,1547,-1548`. -/

namespace LatinGap.Small.S16M2SP31

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidS 16 Euler.Small.S16M2SP31.lemmas :=
  trivial

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidS 16 (Euler.Small.S16M2SP31.cube.map Sat.Literal.negate) :=
  validS_of_cube (validS_of_lemmas (LatinGap.Small.valid_okClauseS (N := 16)) Euler.Small.S16M2SP31.lemmas lemmasValid.mem) Euler.Small.S16M2SP31.cube _
    Euler.Small.S16M2SP31.coreUnsat Euler.Small.S16M2SP31.coreOk

end LatinGap.Small.S16M2SP31

#print axioms LatinGap.Small.S16M2SP31.valid
