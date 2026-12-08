import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup8 : List (PooledRefinementJob 51) := [raw14CompactJob253,raw14CompactJob260,raw14CompactJob267,raw14CompactJob274]
theorem raw14_compact_checked_8 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup8=true := by decide +kernel
#print axioms raw14_compact_checked_8
end FullTurnCertificate
