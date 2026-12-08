import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup36 : List (PooledRefinementJob 51) := [raw14CompactJob1534,raw14CompactJob1541,raw14CompactJob1554,raw14CompactJob1567]
theorem raw14_compact_checked_36 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup36=true := by decide +kernel
#print axioms raw14_compact_checked_36
end FullTurnCertificate
