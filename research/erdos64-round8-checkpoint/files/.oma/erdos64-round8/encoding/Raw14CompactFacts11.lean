import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup11 : List (PooledRefinementJob 51) := [raw14CompactJob337,raw14CompactJob344,raw14CompactJob351,raw14CompactJob358]
theorem raw14_compact_checked_11 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup11=true := by decide +kernel
#print axioms raw14_compact_checked_11
end FullTurnCertificate
