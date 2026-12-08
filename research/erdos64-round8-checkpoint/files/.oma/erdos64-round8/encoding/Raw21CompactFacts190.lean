import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup190 : List (PooledRefinementJob 51) := [raw21CompactJob6426,raw21CompactJob6443,raw21CompactJob6456,raw21CompactJob6481]
theorem raw21_compact_checked_190 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup190=true := by decide +kernel
#print axioms raw21_compact_checked_190
end FullTurnCertificate
