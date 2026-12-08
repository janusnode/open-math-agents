import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup33 : List (PooledRefinementJob 51) := [raw14CompactJob1347,raw14CompactJob1353,raw14CompactJob1359,raw14CompactJob1385]
theorem raw14_compact_checked_33 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup33=true := by decide +kernel
#print axioms raw14_compact_checked_33
end FullTurnCertificate
