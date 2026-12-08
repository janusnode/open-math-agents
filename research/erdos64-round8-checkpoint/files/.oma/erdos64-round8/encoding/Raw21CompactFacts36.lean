import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup36 : List (PooledRefinementJob 51) := [raw21CompactJob154,raw21CompactJob155,raw21CompactJob156,raw21CompactJob157]
theorem raw21_compact_checked_36 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup36=true := by decide +kernel
#print axioms raw21_compact_checked_36
end FullTurnCertificate
