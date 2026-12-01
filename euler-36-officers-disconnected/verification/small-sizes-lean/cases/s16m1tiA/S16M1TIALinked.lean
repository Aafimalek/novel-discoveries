import S16M1TIAKernelTerminal
import S16M1TIACoreOk

/-! Case `s16m1tiA`: size 16, minimum frequency 1, cube `-1622,1519,-1520`. -/

namespace LatinGap.Small.S16M1TIA

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidC 16 Euler.Small.S16M1TIA.lemmas :=
  trivial

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidC 16 (Euler.Small.S16M1TIA.cube.map Sat.Literal.negate) :=
  validC_of_cube (validC_of_lemmas (LatinGap.Small.valid_okClauseCT (N := 16)) Euler.Small.S16M1TIA.lemmas lemmasValid.mem) Euler.Small.S16M1TIA.cube _
    Euler.Small.S16M1TIA.coreUnsat Euler.Small.S16M1TIA.coreOk

end LatinGap.Small.S16M1TIA

#print axioms LatinGap.Small.S16M1TIA.valid
