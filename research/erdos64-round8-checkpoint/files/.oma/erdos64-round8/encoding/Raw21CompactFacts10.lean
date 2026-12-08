import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup10 : List (PooledRefinementJob 51) := [raw21CompactJob49,raw21CompactJob50,raw21CompactJob51,raw21CompactJob52]
theorem raw21_compact_checked_10 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup10=true := by decide +kernel
#print axioms raw21_compact_checked_10
end FullTurnCertificate
