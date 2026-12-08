import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup0 : List (PooledRefinementJob 51) := [raw14CompactJob4,raw14CompactJob16,raw14CompactJob25,raw14CompactJob34]
theorem raw14_compact_checked_0 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup0=true := by decide +kernel
#print axioms raw14_compact_checked_0
end FullTurnCertificate
