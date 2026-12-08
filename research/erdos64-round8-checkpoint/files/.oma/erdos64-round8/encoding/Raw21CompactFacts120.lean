import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup120 : List (PooledRefinementJob 51) := [raw21CompactJob3637,raw21CompactJob3638,raw21CompactJob3639,raw21CompactJob3640]
theorem raw21_compact_checked_120 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup120=true := by decide +kernel
#print axioms raw21_compact_checked_120
end FullTurnCertificate
