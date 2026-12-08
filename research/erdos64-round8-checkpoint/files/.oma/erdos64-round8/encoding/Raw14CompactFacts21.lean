import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup21 : List (PooledRefinementJob 51) := [raw14CompactJob1041,raw14CompactJob1053,raw14CompactJob1060,raw14CompactJob1065]
theorem raw14_compact_checked_21 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup21=true := by decide +kernel
#print axioms raw14_compact_checked_21
end FullTurnCertificate
