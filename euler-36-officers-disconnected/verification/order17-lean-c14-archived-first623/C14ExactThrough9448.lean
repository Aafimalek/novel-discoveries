import C14ExactThrough9440ViaPolarity
import C14ProofChunk9440_9442Draft
import C14ProofChunk9442_9443Draft
import C14ProofChunk9443_9444Draft
import C14ProofChunk9444_9445Draft
import C14ProofChunk9445_9446Draft
import C14ProofChunk9446_9447Draft
import C14ProofChunk9447_9448Draft

namespace Euler.C14.Production
open Euler.C14.IndexedDraft
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

theorem bandThrough9448 (base : Sat.Fmla) : Slice base rowAt 9440 9448 :=
  (compose (compose (chunk_9440_9442 base) (compose (chunk_9442_9443 base) (chunk_9443_9444 base))) (compose (compose (chunk_9444_9445 base) (chunk_9445_9446 base)) (compose (chunk_9446_9447 base) (chunk_9447_9448 base))))

theorem exactArchiveThrough9448 : GoodBelow archivedGlobalCore rowAt 9448 :=
  bandThrough9448 archivedGlobalCore exactArchiveThrough9440ViaPolarity

#print axioms bandThrough9448
#print axioms exactArchiveThrough9448
end Euler.C14.Production
