import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup127 : List (PooledRefinementJob 51) := [raw21CompactJob3670,raw21CompactJob3671,raw21CompactJob3672,raw21CompactJob3673]
theorem raw21_compact_checked_127 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup127=true := by decide +kernel
#print axioms raw21_compact_checked_127
end FullTurnCertificate
