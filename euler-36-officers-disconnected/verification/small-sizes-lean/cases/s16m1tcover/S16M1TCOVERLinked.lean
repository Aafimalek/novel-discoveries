import S16M1TCOVERKernelTerminal
import S16M1TCOVERCoreOk
import S16M1TBLinked
import S16M1TIALinked
import S16M1TIBLinked
import S16M1TIC1Linked
import S16M1TIC2Linked
import S16M1TID1Linked
import S16M1TID2Linked
import S16M1TPINLinked

/-! Case `s16m1tcover`: size 16, minimum frequency 1, cube ``. -/

namespace LatinGap.Small.S16M1TCOVER

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidC 16 Euler.Small.S16M1TCOVER.lemmas :=
  And.intro (LatinGap.Small.S16M1TB.valid) (And.intro (LatinGap.Small.S16M1TIA.valid) (And.intro (LatinGap.Small.S16M1TIB.valid) (And.intro (LatinGap.Small.S16M1TIC1.valid) (And.intro (LatinGap.Small.S16M1TIC2.valid) (And.intro (LatinGap.Small.S16M1TID1.valid) (And.intro (LatinGap.Small.S16M1TID2.valid) (And.intro (LatinGap.Small.S16M1TPIN.valid) (trivial))))))))

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidC 16 (Euler.Small.S16M1TCOVER.cube.map Sat.Literal.negate) :=
  validC_of_cube (validC_of_lemmas (LatinGap.Small.valid_okClauseCT (N := 16)) Euler.Small.S16M1TCOVER.lemmas lemmasValid.mem) Euler.Small.S16M1TCOVER.cube _
    Euler.Small.S16M1TCOVER.coreUnsat Euler.Small.S16M1TCOVER.coreOk

/-- No linear saturated order-6 design of size 16 has minimum frequency 1. -/
theorem no_design {D : Design 6} (hL : Linear D) (hS : Saturated D) (hC : D.card = 16)
    (hmin : ∀ x, 1 ≤ freq D x) {x : Label 6} (hx : freq D x = 1) : False :=
  no_design_of_validC valid hL hS hC hmin hx

end LatinGap.Small.S16M1TCOVER

#print axioms LatinGap.Small.S16M1TCOVER.valid
#print axioms LatinGap.Small.S16M1TCOVER.no_design
