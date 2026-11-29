import C15KernelTerminal
import C16KernelTerminal

example : Sat.Fmla.proof Euler.Batch.C15.core.cnf Sat.Clause.nil :=
  Euler.Batch.C15.coreUnsat

example : Sat.Fmla.proof Euler.Batch.C16.core.cnf Sat.Clause.nil :=
  Euler.Batch.C16.coreUnsat

#print axioms Euler.Batch.C15.coreUnsat
#print axioms Euler.Batch.C16.coreUnsat
