import Raw14CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw14CompactGroup4 : List (PooledRefinementJob 51) := [raw14CompactJob141,raw14CompactJob148,raw14CompactJob155,raw14CompactJob162]
theorem raw14_compact_checked_4 :
    checkPooledRefinementJobs raw14EdgeValues raw14ChunkTargets raw14PooledWords
      raw14ChunkPrune raw14CompactGroup4=true := by decide +kernel
#print axioms raw14_compact_checked_4
end FullTurnCertificate
