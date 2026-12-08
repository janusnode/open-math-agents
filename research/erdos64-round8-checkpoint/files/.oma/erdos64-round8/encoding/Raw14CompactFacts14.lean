import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup14 : List (PooledRefinementJob 51) := [raw14CompactJob427,raw14CompactJob434,raw14CompactJob444,raw14CompactJob454]
theorem raw14_compact_checked_14 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup14=true := by decide +kernel
#print axioms raw14_compact_checked_14
end FullTurnCertificate
