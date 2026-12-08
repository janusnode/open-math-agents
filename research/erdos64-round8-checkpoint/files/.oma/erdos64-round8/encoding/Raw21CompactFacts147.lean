import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup147 : List (PooledRefinementJob 51) := [raw21CompactJob3751,raw21CompactJob3752,raw21CompactJob3753,raw21CompactJob3754]
theorem raw21_compact_checked_147 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup147=true := by decide +kernel
#print axioms raw21_compact_checked_147
end FullTurnCertificate
