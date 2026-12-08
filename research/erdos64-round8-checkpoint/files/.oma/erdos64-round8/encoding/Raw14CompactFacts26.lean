import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup26 : List (PooledRefinementJob 51) := [raw14CompactJob1150,raw14CompactJob1155,raw14CompactJob1160,raw14CompactJob1165]
theorem raw14_compact_checked_26 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup26=true := by decide +kernel
#print axioms raw14_compact_checked_26
end FullTurnCertificate
