import RupThroughDriver

namespace Euler.Batch.C14Rederived

rup_through through9453 9453 (include_str "separate.cnf") (include_str "separate.lrat")

/-- Dense slot 9452 of the separate, deletion-free certificate follows from the sorted core. -/
theorem dense9452 : Sat.Fmla.proof through9453.cnf
    ([-1316, -322, 323, 324, -347, 350, 353, 356, 360, 396, 432, 1304, 1308, -1323,
      1352, 1358, 1400, 1416].map Sat.Literal.ofInt) := through9453

#print axioms Euler.Batch.C14Rederived.dense9452

end Euler.Batch.C14Rederived
