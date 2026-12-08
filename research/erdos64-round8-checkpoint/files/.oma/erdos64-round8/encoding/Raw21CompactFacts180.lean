import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup180 : List (PooledRefinementJob 51) := [raw21CompactJob5532,raw21CompactJob5545,raw21CompactJob5596,raw21CompactJob5647]
theorem raw21_compact_checked_180 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup180=true := by decide +kernel
#print axioms raw21_compact_checked_180
end FullTurnCertificate
