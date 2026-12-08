import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup1 : List (PooledRefinementJob 51) := [raw14CompactJob43,raw14CompactJob52,raw14CompactJob61,raw14CompactJob68]
theorem raw14_compact_checked_1 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup1=true := by decide +kernel
#print axioms raw14_compact_checked_1
end FullTurnCertificate
