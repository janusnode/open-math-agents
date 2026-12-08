import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup22 : List (PooledRefinementJob 51) := [raw14CompactJob1070,raw14CompactJob1075,raw14CompactJob1080,raw14CompactJob1085]
theorem raw14_compact_checked_22 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup22=true := by decide +kernel
#print axioms raw14_compact_checked_22
end FullTurnCertificate
