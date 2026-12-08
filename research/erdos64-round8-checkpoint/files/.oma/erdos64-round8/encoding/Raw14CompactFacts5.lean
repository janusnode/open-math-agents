import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup5 : List (PooledRefinementJob 51) := [raw14CompactJob169,raw14CompactJob176,raw14CompactJob183,raw14CompactJob190]
theorem raw14_compact_checked_5 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup5=true := by decide +kernel
#print axioms raw14_compact_checked_5
end FullTurnCertificate
