import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup9 : List (PooledRefinementJob 51) := [raw14CompactJob281,raw14CompactJob288,raw14CompactJob295,raw14CompactJob302]
theorem raw14_compact_checked_9 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup9=true := by decide +kernel
#print axioms raw14_compact_checked_9
end FullTurnCertificate
