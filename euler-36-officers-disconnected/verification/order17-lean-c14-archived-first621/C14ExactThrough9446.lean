import C14ExactThrough9440ViaPolarity
import C14ProofChunk9440_9442Draft
import C14ProofChunk9442_9443Draft
import C14ProofChunk9443_9444Draft
import C14ProofChunk9444_9445Draft
import C14ProofChunk9445_9446Draft

namespace Euler.C14.Production
open Euler.C14.IndexedDraft
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

theorem bandThrough9446 (base : Sat.Fmla) : Slice base rowAt 9440 9446 :=
  (compose (compose (chunk_9440_9442 base) (chunk_9442_9443 base)) (compose (chunk_9443_9444 base) (compose (chunk_9444_9445 base) (chunk_9445_9446 base))))

theorem exactArchiveThrough9446 : GoodBelow archivedGlobalCore rowAt 9446 :=
  bandThrough9446 archivedGlobalCore exactArchiveThrough9440ViaPolarity

#print axioms bandThrough9446
#print axioms exactArchiveThrough9446
end Euler.C14.Production
