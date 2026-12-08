import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup12 : List (PooledRefinementJob 51) := [raw21CompactJob57,raw21CompactJob58,raw21CompactJob59,raw21CompactJob60]
theorem raw21_compact_checked_12 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup12=true := by decide +kernel
#print axioms raw21_compact_checked_12
end FullTurnCertificate
