import S16M1TIBKernelTerminal
import S16M1TIBCoreOk

/-! Case `s16m1tiB`: size 16, minimum frequency 1, cube `-1622,1520,1546`. -/

namespace LatinGap.Small.S16M1TIB

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidC 16 Euler.Small.S16M1TIB.lemmas :=
  trivial

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidC 16 (Euler.Small.S16M1TIB.cube.map Sat.Literal.negate) :=
  validC_of_cube (validC_of_lemmas (LatinGap.Small.valid_okClauseCT (N := 16)) Euler.Small.S16M1TIB.lemmas lemmasValid.mem) Euler.Small.S16M1TIB.cube _
    Euler.Small.S16M1TIB.coreUnsat Euler.Small.S16M1TIB.coreOk

end LatinGap.Small.S16M1TIB

#print axioms LatinGap.Small.S16M1TIB.valid
