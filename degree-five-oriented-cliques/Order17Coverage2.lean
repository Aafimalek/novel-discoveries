import Order17TableCover

namespace DegreeFiveOClique.Census

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem block00 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 0 0 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block01 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 0 1 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block02 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 0 2 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block03 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 0 3 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block10 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 1 0 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block11 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 1 1 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block12 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 1 2 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block13 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 1 3 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block20 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 2 0 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block21 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 2 1 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block22 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 2 2 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block23 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 2 3 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block30 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 3 0 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block31 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 3 1 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block32 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 3 2 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

private theorem block33 (c d : Fin 4) :
    checkedCoverage 2 (degreeVector 3 3 c d) = true := by
  fin_cases c <;> fin_cases d <;> decide +kernel

/-- Check all four continuation degrees for anchor outdegree 2. -/
theorem coverageSide2 (a b c d : Fin 4) :
    checkedCoverage 2 (degreeVector a b c d) = true := by
  fin_cases a <;> fin_cases b
  · exact block00 c d
  · exact block01 c d
  · exact block02 c d
  · exact block03 c d
  · exact block10 c d
  · exact block11 c d
  · exact block12 c d
  · exact block13 c d
  · exact block20 c d
  · exact block21 c d
  · exact block22 c d
  · exact block23 c d
  · exact block30 c d
  · exact block31 c d
  · exact block32 c d
  · exact block33 c d

#print axioms coverageSide2

end DegreeFiveOClique.Census
