import Q2GeometryCore
import Q2ProofCore

open Lean Elab Term in
/-- The constant `Euler.Families.Q2.core.formula.lo.hi` defined by `rup_core` (numeric name components). -/
elab "coreNode% " lo:num hi:num : term =>
  return mkConst (Name.num (Name.num (`Euler.Families.Q2.core ++ `formula) lo.getNat) hi.getNat)

namespace LatinGap.PairEncoding.Families.Q2Linked
open LatinGap LatinGap.PairEncoding LatinGap.PairEncoding.Families Transport
set_option maxRecDepth 18000
set_option maxHeartbeats 0

theorem band00_eq : band00 = coreNode% 0 865 := by
  rfl

theorem band01_eq : band01 = coreNode% 865 1730 := by
  rfl

theorem band02_eq : band02 = coreNode% 1730 2595 := by
  rfl

theorem band03_eq : band03 = coreNode% 2595 3460 := by
  rfl

theorem band04_eq : band04 = coreNode% 3460 4325 := by
  rfl

theorem band05_eq : band05 = coreNode% 4325 5190 := by
  rfl

theorem band06_eq : band06 = coreNode% 5190 6055 := by
  rfl

theorem band07_eq : band07 = coreNode% 6055 6921 := by
  rfl

theorem band08_eq : band08 = coreNode% 6921 7786 := by
  rfl

theorem band09_eq : band09 = coreNode% 7786 8651 := by
  rfl

theorem band10_eq : band10 = coreNode% 8651 9516 := by
  rfl

theorem band11_eq : band11 = coreNode% 9516 10382 := by
  rfl

theorem band12_eq : band12 = coreNode% 10382 11247 := by
  rfl

theorem band13_eq : band13 = coreNode% 11247 12112 := by
  rfl

theorem band14_eq : band14 = coreNode% 12112 12328 := by
  rfl

theorem band15_eq : band15 = coreNode% 12328 12544 := by
  rfl

theorem band16_eq : band16 = coreNode% 12544 12760 := by
  rfl

theorem band17_eq : band17 = coreNode% 12760 12977 := by
  rfl

theorem band18_eq : band18 = coreNode% 12977 13193 := by
  rfl

theorem band19_eq : band19 = coreNode% 13193 13410 := by
  rfl

theorem band20_eq : band20 = coreNode% 13410 13626 := by
  rfl

theorem band21_eq : band21 = coreNode% 13626 13680 := by
  rfl

theorem band22_eq : band22 = coreNode% 13680 13734 := by
  rfl

theorem band23_eq : band23 = coreNode% 13734 13788 := by
  rfl

theorem band24_eq : band24 = coreNode% 13788 13815 := by
  rfl

theorem band25_eq : band25 = coreNode% 13815 13843 := by
  rfl

theorem exactRawCore : coreFormula = Euler.Families.Q2.core.cnf :=
  (congrArg₂ Sat.Fmla.and ((congrArg₂ Sat.Fmla.and ((congrArg₂ Sat.Fmla.and ((congrArg₂ Sat.Fmla.and (band00_eq) (band01_eq) : Sat.Fmla.and (band00) (band01) = coreNode% 0 1730)) ((congrArg₂ Sat.Fmla.and (band02_eq) (band03_eq) : Sat.Fmla.and (band02) (band03) = coreNode% 1730 3460)) : Sat.Fmla.and (Sat.Fmla.and (band00) (band01)) (Sat.Fmla.and (band02) (band03)) = coreNode% 0 3460)) ((congrArg₂ Sat.Fmla.and ((congrArg₂ Sat.Fmla.and (band04_eq) (band05_eq) : Sat.Fmla.and (band04) (band05) = coreNode% 3460 5190)) ((congrArg₂ Sat.Fmla.and (band06_eq) (band07_eq) : Sat.Fmla.and (band06) (band07) = coreNode% 5190 6921)) : Sat.Fmla.and (Sat.Fmla.and (band04) (band05)) (Sat.Fmla.and (band06) (band07)) = coreNode% 3460 6921)) : Sat.Fmla.and (Sat.Fmla.and (Sat.Fmla.and (band00) (band01)) (Sat.Fmla.and (band02) (band03))) (Sat.Fmla.and (Sat.Fmla.and (band04) (band05)) (Sat.Fmla.and (band06) (band07))) = coreNode% 0 6921)) ((congrArg₂ Sat.Fmla.and ((congrArg₂ Sat.Fmla.and ((congrArg₂ Sat.Fmla.and (band08_eq) (band09_eq) : Sat.Fmla.and (band08) (band09) = coreNode% 6921 8651)) ((congrArg₂ Sat.Fmla.and (band10_eq) (band11_eq) : Sat.Fmla.and (band10) (band11) = coreNode% 8651 10382)) : Sat.Fmla.and (Sat.Fmla.and (band08) (band09)) (Sat.Fmla.and (band10) (band11)) = coreNode% 6921 10382)) ((congrArg₂ Sat.Fmla.and ((congrArg₂ Sat.Fmla.and (band12_eq) (band13_eq) : Sat.Fmla.and (band12) (band13) = coreNode% 10382 12112)) ((congrArg₂ Sat.Fmla.and ((congrArg₂ Sat.Fmla.and ((congrArg₂ Sat.Fmla.and (band14_eq) (band15_eq) : Sat.Fmla.and (band14) (band15) = coreNode% 12112 12544)) ((congrArg₂ Sat.Fmla.and (band16_eq) (band17_eq) : Sat.Fmla.and (band16) (band17) = coreNode% 12544 12977)) : Sat.Fmla.and (Sat.Fmla.and (band14) (band15)) (Sat.Fmla.and (band16) (band17)) = coreNode% 12112 12977)) ((congrArg₂ Sat.Fmla.and ((congrArg₂ Sat.Fmla.and (band18_eq) (band19_eq) : Sat.Fmla.and (band18) (band19) = coreNode% 12977 13410)) ((congrArg₂ Sat.Fmla.and (band20_eq) ((congrArg₂ Sat.Fmla.and ((congrArg₂ Sat.Fmla.and (band21_eq) (band22_eq) : Sat.Fmla.and (band21) (band22) = coreNode% 13626 13734)) ((congrArg₂ Sat.Fmla.and (band23_eq) ((congrArg₂ Sat.Fmla.and (band24_eq) (band25_eq) : Sat.Fmla.and (band24) (band25) = coreNode% 13788 13843)) : Sat.Fmla.and (band23) (Sat.Fmla.and (band24) (band25)) = coreNode% 13734 13843)) : Sat.Fmla.and (Sat.Fmla.and (band21) (band22)) (Sat.Fmla.and (band23) (Sat.Fmla.and (band24) (band25))) = coreNode% 13626 13843)) : Sat.Fmla.and (band20) (Sat.Fmla.and (Sat.Fmla.and (band21) (band22)) (Sat.Fmla.and (band23) (Sat.Fmla.and (band24) (band25)))) = coreNode% 13410 13843)) : Sat.Fmla.and (Sat.Fmla.and (band18) (band19)) (Sat.Fmla.and (band20) (Sat.Fmla.and (Sat.Fmla.and (band21) (band22)) (Sat.Fmla.and (band23) (Sat.Fmla.and (band24) (band25))))) = coreNode% 12977 13843)) : Sat.Fmla.and (Sat.Fmla.and (Sat.Fmla.and (band14) (band15)) (Sat.Fmla.and (band16) (band17))) (Sat.Fmla.and (Sat.Fmla.and (band18) (band19)) (Sat.Fmla.and (band20) (Sat.Fmla.and (Sat.Fmla.and (band21) (band22)) (Sat.Fmla.and (band23) (Sat.Fmla.and (band24) (band25)))))) = coreNode% 12112 13843)) : Sat.Fmla.and (Sat.Fmla.and (band12) (band13)) (Sat.Fmla.and (Sat.Fmla.and (Sat.Fmla.and (band14) (band15)) (Sat.Fmla.and (band16) (band17))) (Sat.Fmla.and (Sat.Fmla.and (band18) (band19)) (Sat.Fmla.and (band20) (Sat.Fmla.and (Sat.Fmla.and (band21) (band22)) (Sat.Fmla.and (band23) (Sat.Fmla.and (band24) (band25))))))) = coreNode% 10382 13843)) : Sat.Fmla.and (Sat.Fmla.and (Sat.Fmla.and (band08) (band09)) (Sat.Fmla.and (band10) (band11))) (Sat.Fmla.and (Sat.Fmla.and (band12) (band13)) (Sat.Fmla.and (Sat.Fmla.and (Sat.Fmla.and (band14) (band15)) (Sat.Fmla.and (band16) (band17))) (Sat.Fmla.and (Sat.Fmla.and (band18) (band19)) (Sat.Fmla.and (band20) (Sat.Fmla.and (Sat.Fmla.and (band21) (band22)) (Sat.Fmla.and (band23) (Sat.Fmla.and (band24) (band25)))))))) = coreNode% 6921 13843)) : Sat.Fmla.and (Sat.Fmla.and (Sat.Fmla.and (Sat.Fmla.and (band00) (band01)) (Sat.Fmla.and (band02) (band03))) (Sat.Fmla.and (Sat.Fmla.and (band04) (band05)) (Sat.Fmla.and (band06) (band07)))) (Sat.Fmla.and (Sat.Fmla.and (Sat.Fmla.and (band08) (band09)) (Sat.Fmla.and (band10) (band11))) (Sat.Fmla.and (Sat.Fmla.and (band12) (band13)) (Sat.Fmla.and (Sat.Fmla.and (Sat.Fmla.and (band14) (band15)) (Sat.Fmla.and (band16) (band17))) (Sat.Fmla.and (Sat.Fmla.and (band18) (band19)) (Sat.Fmla.and (band20) (Sat.Fmla.and (Sat.Fmla.and (band21) (band22)) (Sat.Fmla.and (band23) (Sat.Fmla.and (band24) (band25))))))))) = coreNode% 0 13843)

#print axioms exactRawCore
end LatinGap.PairEncoding.Families.Q2Linked
