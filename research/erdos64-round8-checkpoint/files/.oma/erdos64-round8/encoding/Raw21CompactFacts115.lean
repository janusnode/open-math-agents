import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup115 : List (PooledRefinementJob 51) := [raw21CompactJob3617,raw21CompactJob3618,raw21CompactJob3619,raw21CompactJob3620]
theorem raw21_compact_checked_115 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup115=true := by decide +kernel
#print axioms raw21_compact_checked_115
end FullTurnCertificate
