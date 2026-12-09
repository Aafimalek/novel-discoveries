import Lean
open Lean Elab Command

/-!
Negative control for the kernel replay in `build.sh` (not part of the proof).

`debug.skipKernelTC` adds a false theorem without kernel checking. `lean`
accepts this file and `#print axioms uses_smuggled` reports no axioms, so an
axiom audit alone cannot detect it. `leanchecker Smuggle` replays the
declarations through the kernel and must reject `smuggled`; `build.sh` fails
if it does not.
-/

set_option debug.skipKernelTC true in
run_cmd liftCoreM (addDecl (Declaration.thmDecl { name := `smuggled, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }))

theorem uses_smuggled : False := smuggled
#print axioms uses_smuggled
