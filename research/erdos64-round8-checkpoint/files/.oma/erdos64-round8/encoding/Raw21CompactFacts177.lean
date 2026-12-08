import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup177 : List (PooledRefinementJob 51) := [raw21CompactJob5272,raw21CompactJob5295,raw21CompactJob5308,raw21CompactJob5335]
theorem raw21_compact_checked_177 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup177=true := by decide +kernel
#print axioms raw21_compact_checked_177
end FullTurnCertificate
