import S16M2TCOVERKernelTerminal
import S16M2TCOVERCoreOk
import S16M2T1111Z33Linked
import S16M2T31Linked
import S16M2T4Linked
import S16M2T1111X23Linked
import S16M2T1111Y33Linked
import S16M2T1111Z22Linked
import S16M2T1111Z32Linked
import S16M2T211Linked
import S16M2T22Linked
import S16M2T1111X33Linked
import S16M2T1111Y23Linked
import S16M2T1111Y32Linked
import S16M2T1111Z23Linked

/-! Case `s16m2tcover`: size 16, minimum frequency 2, cube ``. -/

namespace LatinGap.Small.S16M2TCOVER

open LatinGap LatinGap.Small

theorem lemmasValid : AllValidM 16 Euler.Small.S16M2TCOVER.lemmas :=
  And.intro (LatinGap.Small.S16M2T1111Z33.valid) (And.intro (LatinGap.Small.S16M2T31.valid) (And.intro (LatinGap.Small.S16M2T4.valid) (And.intro (LatinGap.Small.S16M2T1111X23.valid) (And.intro (LatinGap.Small.S16M2T1111Y33.valid) (And.intro (LatinGap.Small.S16M2T1111Z22.valid) (And.intro (LatinGap.Small.S16M2T1111Z32.valid) (And.intro (LatinGap.Small.S16M2T211.valid) (And.intro (LatinGap.Small.S16M2T22.valid) (And.intro (LatinGap.Small.S16M2T1111X33.valid) (And.intro (LatinGap.Small.S16M2T1111Y23.valid) (And.intro (LatinGap.Small.S16M2T1111Y32.valid) (And.intro (LatinGap.Small.S16M2T1111Z23.valid) (trivial)))))))))))))

/-- The negated cube is valid for every normalized design. -/
theorem valid : ValidM 16 (Euler.Small.S16M2TCOVER.cube.map Sat.Literal.negate) :=
  validM_of_cube (validM_of_lemmas (LatinGap.Small.valid_okClauseMHT (N := 16)) Euler.Small.S16M2TCOVER.lemmas lemmasValid.mem) Euler.Small.S16M2TCOVER.cube _
    Euler.Small.S16M2TCOVER.coreUnsat Euler.Small.S16M2TCOVER.coreOk

/-- No linear saturated order-6 design of size 16 has minimum frequency 2. -/
theorem no_design {D : Design 6} (hL : Linear D) (hS : Saturated D) (hC : D.card = 16)
    (hmin : ∀ x, 2 ≤ freq D x) {x : Label 6} (hx : freq D x = 2) : False :=
  no_design_of_validM (by norm_num) valid hL hS hC hmin hx

end LatinGap.Small.S16M2TCOVER

#print axioms LatinGap.Small.S16M2TCOVER.valid
#print axioms LatinGap.Small.S16M2TCOVER.no_design
