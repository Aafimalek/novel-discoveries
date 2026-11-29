import RupThroughDriver

namespace Euler.C14.Production

rup_through archive11673_from580 581 (include_str "archived-row.cnf") (include_str "archived-row.lrat")

theorem archive11673_signed : Sat.Fmla.proof archive11673_from580.cnf
    ([-1316, -322, 323, 324, -347, 350, 353, 356, 360, 396, 432, 1304, 1308, -1323,
      1352, 1358, 1400, 1416].map Sat.Literal.ofInt) := archive11673_from580

#print axioms Euler.C14.Production.archive11673_signed

end Euler.C14.Production
