import S16M1TBKernelTerminal
import S16M1TBCoreOk

/-! Case `s16m1tb`: size 16, minimum frequency 1, cube `1622`. -/

namespace LatinGap.Small.S16M1TB

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidC 16 Euler.Small.S16M1TB.lemmas :=
  trivial

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidC 16 (Euler.Small.S16M1TB.cube.map Sat.Literal.negate) :=
  validC_of_cube (validC_of_lemmas (LatinGap.Small.valid_okClauseCT (N := 16)) Euler.Small.S16M1TB.lemmas lemmasValid.mem) Euler.Small.S16M1TB.cube _
    Euler.Small.S16M1TB.coreUnsat Euler.Small.S16M1TB.coreOk

end LatinGap.Small.S16M1TB

#print axioms LatinGap.Small.S16M1TB.valid
