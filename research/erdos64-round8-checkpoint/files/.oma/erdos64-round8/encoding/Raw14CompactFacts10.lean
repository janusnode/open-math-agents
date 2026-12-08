import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup10 : List (PooledRefinementJob 51) := [raw14CompactJob309,raw14CompactJob316,raw14CompactJob323,raw14CompactJob330]
theorem raw14_compact_checked_10 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup10=true := by decide +kernel
#print axioms raw14_compact_checked_10
end FullTurnCertificate
