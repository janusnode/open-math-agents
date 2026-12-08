import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup112 : List (PooledRefinementJob 51) := [raw21CompactJob3605,raw21CompactJob3606,raw21CompactJob3607,raw21CompactJob3608]
theorem raw21_compact_checked_112 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup112=true := by decide +kernel
#print axioms raw21_compact_checked_112
end FullTurnCertificate
