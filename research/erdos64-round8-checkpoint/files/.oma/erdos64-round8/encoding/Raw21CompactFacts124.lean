import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup124 : List (PooledRefinementJob 51) := [raw21CompactJob3658,raw21CompactJob3659,raw21CompactJob3660,raw21CompactJob3661]
theorem raw21_compact_checked_124 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup124=true := by decide +kernel
#print axioms raw21_compact_checked_124
end FullTurnCertificate
