import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup35 : List (PooledRefinementJob 51) := [raw14CompactJob1455,raw14CompactJob1461,raw14CompactJob1467,raw14CompactJob1523]
theorem raw14_compact_checked_35 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup35=true := by decide +kernel
#print axioms raw14_compact_checked_35
end FullTurnCertificate
