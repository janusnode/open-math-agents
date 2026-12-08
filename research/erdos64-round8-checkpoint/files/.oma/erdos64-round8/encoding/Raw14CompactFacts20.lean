import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup20 : List (PooledRefinementJob 51) := [raw14CompactJob983,raw14CompactJob998,raw14CompactJob1007,raw14CompactJob1024]
theorem raw14_compact_checked_20 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup20=true := by decide +kernel
#print axioms raw14_compact_checked_20
end FullTurnCertificate
