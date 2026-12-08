import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup34 : List (PooledRefinementJob 51) := [raw14CompactJob1411,raw14CompactJob1427,raw14CompactJob1438,raw14CompactJob1449]
theorem raw14_compact_checked_34 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup34=true := by decide +kernel
#print axioms raw14_compact_checked_34
end FullTurnCertificate
