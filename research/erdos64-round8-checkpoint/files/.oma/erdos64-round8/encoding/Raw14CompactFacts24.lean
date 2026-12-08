import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup24 : List (PooledRefinementJob 51) := [raw14CompactJob1110,raw14CompactJob1115,raw14CompactJob1120,raw14CompactJob1125]
theorem raw14_compact_checked_24 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup24=true := by decide +kernel
#print axioms raw14_compact_checked_24
end FullTurnCertificate
