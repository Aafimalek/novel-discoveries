import S16M1TIC1KernelTerminal
import S16M1TIC1CoreOk

/-! Case `s16m1tiC1`: size 16, minimum frequency 1, cube `-1622,1521,-1522,1527,-1528,1533,-1534,1539,-1540,1545,-1546,1555,-1556`. -/

namespace LatinGap.Small.S16M1TIC1

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidC 16 Euler.Small.S16M1TIC1.lemmas :=
  trivial

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidC 16 (Euler.Small.S16M1TIC1.cube.map Sat.Literal.negate) :=
  validC_of_cube (validC_of_lemmas (LatinGap.Small.valid_okClauseCT (N := 16)) Euler.Small.S16M1TIC1.lemmas lemmasValid.mem) Euler.Small.S16M1TIC1.cube _
    Euler.Small.S16M1TIC1.coreUnsat Euler.Small.S16M1TIC1.coreOk

end LatinGap.Small.S16M1TIC1

#print axioms LatinGap.Small.S16M1TIC1.valid
