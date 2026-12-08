import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup30 : List (PooledRefinementJob 51) := [raw14CompactJob1230,raw14CompactJob1237,raw14CompactJob1242,raw14CompactJob1248]
theorem raw14_compact_checked_30 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup30=true := by decide +kernel
#print axioms raw14_compact_checked_30
end FullTurnCertificate
