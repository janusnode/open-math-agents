import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup3 : List (PooledRefinementJob 51) := [raw14CompactJob109,raw14CompactJob116,raw14CompactJob125,raw14CompactJob132]
theorem raw14_compact_checked_3 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup3=true := by decide +kernel
#print axioms raw14_compact_checked_3
end FullTurnCertificate
