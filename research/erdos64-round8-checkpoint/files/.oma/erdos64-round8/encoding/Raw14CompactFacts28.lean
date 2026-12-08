import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup28 : List (PooledRefinementJob 51) := [raw14CompactJob1190,raw14CompactJob1195,raw14CompactJob1200,raw14CompactJob1205]
theorem raw14_compact_checked_28 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup28=true := by decide +kernel
#print axioms raw14_compact_checked_28
end FullTurnCertificate
