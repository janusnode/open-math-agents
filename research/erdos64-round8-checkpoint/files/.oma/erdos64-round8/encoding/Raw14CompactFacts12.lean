import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup12 : List (PooledRefinementJob 51) := [raw14CompactJob365,raw14CompactJob372,raw14CompactJob379,raw14CompactJob386]
theorem raw14_compact_checked_12 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup12=true := by decide +kernel
#print axioms raw14_compact_checked_12
end FullTurnCertificate
