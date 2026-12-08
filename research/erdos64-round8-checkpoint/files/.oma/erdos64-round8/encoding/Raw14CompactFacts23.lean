import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup23 : List (PooledRefinementJob 51) := [raw14CompactJob1090,raw14CompactJob1095,raw14CompactJob1100,raw14CompactJob1105]
theorem raw14_compact_checked_23 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup23=true := by decide +kernel
#print axioms raw14_compact_checked_23
end FullTurnCertificate
