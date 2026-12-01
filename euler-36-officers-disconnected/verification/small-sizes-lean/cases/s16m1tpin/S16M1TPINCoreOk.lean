import S16M1TPINProofCore
import SmallIsoPin
import SmallCheck

namespace Euler.Small.S16M1TPIN

/-- The cube of case `s16m1tpin`: `LatinGap.Small.isoCube`. -/
def cube : List Sat.Literal := LatinGap.Small.isoCube

/-- The clause checker of case `s16m1tpin` (base, pinned units, cube units). -/
def chk (c : List Sat.Literal) : Bool :=
  (LatinGap.Small.okClauseCT 16 c || LatinGap.Small.chkPin c) || LatinGap.Small.unitOf cube c

-- Every clause of the refuted core passes the checker.
rup_core_check Euler.Small.S16M1TPIN.core 5732 coreOk Euler.Small.S16M1TPIN.chk

end Euler.Small.S16M1TPIN

#print axioms Euler.Small.S16M1TPIN.coreOk
