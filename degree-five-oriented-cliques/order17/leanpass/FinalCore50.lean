import Order17KernelRup

set_option maxRecDepth 50000
set_option maxHeartbeats 0

factored_order17_rup branch_2_50_2
  (include_str "case-2-50-2/core.cnf") (include_str "case-2-50-2/core.lrat")

#print axioms branch_2_50_2
