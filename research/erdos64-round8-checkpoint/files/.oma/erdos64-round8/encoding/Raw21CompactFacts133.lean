import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup133 : List (PooledRefinementJob 51) := [raw21CompactJob3694,raw21CompactJob3695,raw21CompactJob3696,raw21CompactJob3697]
theorem raw21_compact_checked_133 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup133=true := by decide +kernel
#print axioms raw21_compact_checked_133
end FullTurnCertificate
