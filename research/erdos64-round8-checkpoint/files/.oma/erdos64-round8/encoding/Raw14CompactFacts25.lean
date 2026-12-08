import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup25 : List (PooledRefinementJob 51) := [raw14CompactJob1130,raw14CompactJob1135,raw14CompactJob1140,raw14CompactJob1145]
theorem raw14_compact_checked_25 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup25=true := by decide +kernel
#print axioms raw14_compact_checked_25
end FullTurnCertificate
