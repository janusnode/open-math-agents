import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup18 : List (PooledRefinementJob 51) := [raw14CompactJob786,raw14CompactJob822,raw14CompactJob844,raw14CompactJob859]
theorem raw14_compact_checked_18 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup18=true := by decide +kernel
#print axioms raw14_compact_checked_18
end FullTurnCertificate
