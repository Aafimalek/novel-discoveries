import C14ExactThrough9429ViaPolarity
import C14ProofChunk9429_9430Draft
import C14ProofChunk9430_9432Draft
import C14ProofChunk9432_9433Draft
import C14ProofChunk9433_9434Draft
import C14ProofChunk9434_9435Draft
import C14ProofChunk9435_9436Draft
import C14ProofChunk9436_9437Draft
import C14ProofChunk9437_9438Draft
import C14ProofChunk9438_9439Draft

namespace Euler.C14.Production
open Euler.C14.IndexedDraft
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

theorem bandThrough9439 (base : Sat.Fmla) : Slice base rowAt 9429 9439 :=
  (compose (compose (compose (chunk_9429_9430 base) (chunk_9430_9432 base)) (compose (chunk_9432_9433 base) (chunk_9433_9434 base))) (compose (compose (chunk_9434_9435 base) (chunk_9435_9436 base)) (compose (chunk_9436_9437 base) (compose (chunk_9437_9438 base) (chunk_9438_9439 base)))))

theorem exactArchiveThrough9439 : GoodBelow archivedGlobalCore rowAt 9439 :=
  bandThrough9439 archivedGlobalCore exactArchiveThrough9429ViaPolarity

#print axioms bandThrough9439
#print axioms exactArchiveThrough9439
end Euler.C14.Production
