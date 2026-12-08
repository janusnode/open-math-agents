import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup13 : List (PooledRefinementJob 51) := [raw14CompactJob393,raw14CompactJob403,raw14CompactJob413,raw14CompactJob420]
theorem raw14_compact_checked_13 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup13=true := by decide +kernel
#print axioms raw14_compact_checked_13
end FullTurnCertificate
