import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup165 : List (PooledRefinementJob 51) := [raw21CompactJob4555,raw21CompactJob4556,raw21CompactJob4557,raw21CompactJob4558]
theorem raw21_compact_checked_165 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup165=true := by decide +kernel
#print axioms raw21_compact_checked_165
end FullTurnCertificate
