import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup53 : List (PooledRefinementJob 51) := [raw21CompactJob234,raw21CompactJob275,raw21CompactJob276,raw21CompactJob277]
theorem raw21_compact_checked_53 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup53=true := by decide +kernel
#print axioms raw21_compact_checked_53
end FullTurnCertificate
