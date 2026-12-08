import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup49 : List (PooledRefinementJob 51) := [raw21CompactJob218,raw21CompactJob219,raw21CompactJob220,raw21CompactJob221]
theorem raw21_compact_checked_49 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup49=true := by decide +kernel
#print axioms raw21_compact_checked_49
end FullTurnCertificate
