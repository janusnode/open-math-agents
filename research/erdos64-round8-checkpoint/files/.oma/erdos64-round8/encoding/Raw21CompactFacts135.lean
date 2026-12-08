import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup135 : List (PooledRefinementJob 51) := [raw21CompactJob3702,raw21CompactJob3703,raw21CompactJob3704,raw21CompactJob3706]
theorem raw21_compact_checked_135 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup135=true := by decide +kernel
#print axioms raw21_compact_checked_135
end FullTurnCertificate
