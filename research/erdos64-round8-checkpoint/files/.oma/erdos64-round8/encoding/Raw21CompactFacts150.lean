import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup150 : List (PooledRefinementJob 51) := [raw21CompactJob3855,raw21CompactJob3891,raw21CompactJob3927,raw21CompactJob3947]
theorem raw21_compact_checked_150 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup150=true := by decide +kernel
#print axioms raw21_compact_checked_150
end FullTurnCertificate
