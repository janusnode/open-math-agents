import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup15 : List (PooledRefinementJob 51) := [raw14CompactJob471,raw14CompactJob479,raw14CompactJob559,raw14CompactJob595]
theorem raw14_compact_checked_15 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup15=true := by decide +kernel
#print axioms raw14_compact_checked_15
end FullTurnCertificate
