import C14Replay008
import C14DirectPrefix

namespace Euler.C14.Production

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem directCoreIdentity : archivedGlobalCore = ordered11673.cnf := by
  unfold archivedGlobalCore
  rfl

#print axioms directCoreIdentity

end Euler.C14.Production
