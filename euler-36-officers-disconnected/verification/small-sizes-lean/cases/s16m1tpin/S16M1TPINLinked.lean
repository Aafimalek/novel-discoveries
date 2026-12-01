import S16M1TPINKernelTerminal
import S16M1TPINCoreOk

/-! Case `s16m1tpin`: size 16, minimum frequency 1, isolated anchor word, frequencies three. -/

namespace LatinGap.Small.S16M1TPIN

open LatinGap LatinGap.Small

/-- The negated cube is valid for every normalized, coordinate-sorted design. -/
theorem valid : ValidC 16 (Euler.Small.S16M1TPIN.cube.map Sat.Literal.negate) :=
  validC_of_isoPin (LatinGap.Small.valid_okClauseCT (N := 16)) _ Euler.Small.S16M1TPIN.coreUnsat Euler.Small.S16M1TPIN.coreOk

end LatinGap.Small.S16M1TPIN

#print axioms LatinGap.Small.S16M1TPIN.valid
