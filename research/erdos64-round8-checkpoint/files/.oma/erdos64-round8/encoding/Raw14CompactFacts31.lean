import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup31 : List (PooledRefinementJob 51) := [raw14CompactJob1254,raw14CompactJob1280,raw14CompactJob1291,raw14CompactJob1302]
theorem raw14_compact_checked_31 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup31=true := by decide +kernel
#print axioms raw14_compact_checked_31
end FullTurnCertificate
