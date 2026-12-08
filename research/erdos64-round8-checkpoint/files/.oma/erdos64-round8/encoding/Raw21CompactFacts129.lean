import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup129 : List (PooledRefinementJob 51) := [raw21CompactJob3678,raw21CompactJob3679,raw21CompactJob3680,raw21CompactJob3681]
theorem raw21_compact_checked_129 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup129=true := by decide +kernel
#print axioms raw21_compact_checked_129
end FullTurnCertificate
