import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup113 : List (PooledRefinementJob 51) := [raw21CompactJob3609,raw21CompactJob3610,raw21CompactJob3611,raw21CompactJob3612]
theorem raw21_compact_checked_113 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup113=true := by decide +kernel
#print axioms raw21_compact_checked_113
end FullTurnCertificate
