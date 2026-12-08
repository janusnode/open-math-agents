import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup6 : List (PooledRefinementJob 51) := [raw14CompactJob197,raw14CompactJob204,raw14CompactJob211,raw14CompactJob218]
theorem raw14_compact_checked_6 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup6=true := by decide +kernel
#print axioms raw14_compact_checked_6
end FullTurnCertificate
