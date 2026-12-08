import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup41 : List (PooledRefinementJob 51) := [raw21CompactJob186,raw21CompactJob187,raw21CompactJob188,raw21CompactJob189]
theorem raw21_compact_checked_41 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup41=true := by decide +kernel
#print axioms raw21_compact_checked_41
end FullTurnCertificate
