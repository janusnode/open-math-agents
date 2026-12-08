import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup16 : List (PooledRefinementJob 51) := [raw14CompactJob617,raw14CompactJob632,raw14CompactJob675,raw14CompactJob683]
theorem raw14_compact_checked_16 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup16=true := by decide +kernel
#print axioms raw14_compact_checked_16
end FullTurnCertificate
