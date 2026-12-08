import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup96 : List (PooledRefinementJob 51) := [raw21CompactJob3540,raw21CompactJob3541,raw21CompactJob3542,raw21CompactJob3543]
theorem raw21_compact_checked_96 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup96=true := by decide +kernel
#print axioms raw21_compact_checked_96
end FullTurnCertificate
