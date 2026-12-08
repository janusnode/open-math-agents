import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup30 : List (PooledRefinementJob 51) := [raw21CompactJob130,raw21CompactJob131,raw21CompactJob132,raw21CompactJob133]
theorem raw21_compact_checked_30 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup30=true := by decide +kernel
#print axioms raw21_compact_checked_30
end FullTurnCertificate
