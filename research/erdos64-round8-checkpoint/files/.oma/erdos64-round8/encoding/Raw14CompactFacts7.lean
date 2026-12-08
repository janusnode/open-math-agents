import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup7 : List (PooledRefinementJob 51) := [raw14CompactJob225,raw14CompactJob232,raw14CompactJob239,raw14CompactJob246]
theorem raw14_compact_checked_7 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup7=true := by decide +kernel
#print axioms raw14_compact_checked_7
end FullTurnCertificate
