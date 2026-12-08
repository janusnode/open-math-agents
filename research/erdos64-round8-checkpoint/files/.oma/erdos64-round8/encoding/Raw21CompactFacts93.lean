import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup93 : List (PooledRefinementJob 51) := [raw21CompactJob3528,raw21CompactJob3529,raw21CompactJob3530,raw21CompactJob3531]
theorem raw21_compact_checked_93 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup93=true := by decide +kernel
#print axioms raw21_compact_checked_93
end FullTurnCertificate
