import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup148 : List (PooledRefinementJob 51) := [raw21CompactJob3755,raw21CompactJob3756,raw21CompactJob3757,raw21CompactJob3759]
theorem raw21_compact_checked_148 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup148=true := by decide +kernel
#print axioms raw21_compact_checked_148
end FullTurnCertificate
