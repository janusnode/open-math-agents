import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup17 : List (PooledRefinementJob 51) := [raw14CompactJob705,raw14CompactJob713,raw14CompactJob728,raw14CompactJob743]
theorem raw14_compact_checked_17 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup17=true := by decide +kernel
#print axioms raw14_compact_checked_17
end FullTurnCertificate
