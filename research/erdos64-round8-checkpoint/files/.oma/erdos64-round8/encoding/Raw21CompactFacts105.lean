import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup105 : List (PooledRefinementJob 51) := [raw21CompactJob3576,raw21CompactJob3577,raw21CompactJob3578,raw21CompactJob3579]
theorem raw21_compact_checked_105 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup105=true := by decide +kernel
#print axioms raw21_compact_checked_105
end FullTurnCertificate
