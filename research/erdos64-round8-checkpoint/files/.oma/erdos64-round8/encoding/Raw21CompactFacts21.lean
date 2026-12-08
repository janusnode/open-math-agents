import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup21 : List (PooledRefinementJob 51) := [raw21CompactJob94,raw21CompactJob95,raw21CompactJob96,raw21CompactJob97]
theorem raw21_compact_checked_21 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup21=true := by decide +kernel
#print axioms raw21_compact_checked_21
end FullTurnCertificate
