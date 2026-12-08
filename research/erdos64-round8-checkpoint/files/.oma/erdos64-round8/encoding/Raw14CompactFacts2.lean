import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup2 : List (PooledRefinementJob 51) := [raw14CompactJob77,raw14CompactJob84,raw14CompactJob93,raw14CompactJob100]
theorem raw14_compact_checked_2 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup2=true := by decide +kernel
#print axioms raw14_compact_checked_2
end FullTurnCertificate
