import C14ExactThrough9440ViaPolarity
import C14ProofChunk9440_9442Draft
import C14ProofChunk9442_9443Draft
import C14ProofChunk9443_9444Draft
import C14ProofChunk9444_9445Draft
import C14ProofChunk9445_9446Draft
import C14ProofChunk9446_9447Draft
import C14ProofChunk9447_9448Draft
import C14ProofChunk9448_9449Draft
import C14ProofChunk9449_9450Draft
import C14ProofChunk9450_9451Draft
import C14ProofChunk9451_9452Draft

namespace Euler.C14.Production
open Euler.C14.IndexedDraft
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

theorem bandThrough9452 (base : Sat.Fmla) : Slice base rowAt 9440 9452 :=
  (compose (compose (compose (chunk_9440_9442 base) (chunk_9442_9443 base)) (compose (chunk_9443_9444 base) (compose (chunk_9444_9445 base) (chunk_9445_9446 base)))) (compose (compose (chunk_9446_9447 base) (compose (chunk_9447_9448 base) (chunk_9448_9449 base))) (compose (chunk_9449_9450 base) (compose (chunk_9450_9451 base) (chunk_9451_9452 base)))))

theorem exactArchiveThrough9452 : GoodBelow archivedGlobalCore rowAt 9452 :=
  bandThrough9452 archivedGlobalCore exactArchiveThrough9440ViaPolarity

#print axioms bandThrough9452
#print axioms exactArchiveThrough9452
end Euler.C14.Production
