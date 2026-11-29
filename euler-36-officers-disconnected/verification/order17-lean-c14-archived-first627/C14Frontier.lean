import RupThroughDriver

namespace Euler.Batch.C14Rederived

rup_through dense9452_fromFrontier 713 (include_str "frontier.cnf") (include_str "frontier.lrat")

theorem dense9452_signed : Sat.Fmla.proof dense9452_fromFrontier.cnf
    ([-1316, -322, 323, 324, -347, 350, 353, 356, 360, 396, 432, 1304, 1308, -1323,
      1352, 1358, 1400, 1416].map Sat.Literal.ofInt) := dense9452_fromFrontier

#print axioms Euler.Batch.C14Rederived.dense9452_signed

end Euler.Batch.C14Rederived
