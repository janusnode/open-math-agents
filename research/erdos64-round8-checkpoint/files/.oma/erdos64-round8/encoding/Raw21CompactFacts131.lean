import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup131 : List (PooledRefinementJob 51) := [raw21CompactJob3686,raw21CompactJob3687,raw21CompactJob3688,raw21CompactJob3689]
theorem raw21_compact_checked_131 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup131=true := by decide +kernel
#print axioms raw21_compact_checked_131
end FullTurnCertificate
