import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup136 : List (PooledRefinementJob 51) := [raw21CompactJob3707,raw21CompactJob3708,raw21CompactJob3709,raw21CompactJob3710]
theorem raw21_compact_checked_136 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup136=true := by decide +kernel
#print axioms raw21_compact_checked_136
end FullTurnCertificate
