import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup13 : List (PooledRefinementJob 51) := [raw21CompactJob61,raw21CompactJob62,raw21CompactJob63,raw21CompactJob64]
theorem raw21_compact_checked_13 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup13=true := by decide +kernel
#print axioms raw21_compact_checked_13
end FullTurnCertificate
