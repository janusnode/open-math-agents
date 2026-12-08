import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup95 : List (PooledRefinementJob 51) := [raw21CompactJob3536,raw21CompactJob3537,raw21CompactJob3538,raw21CompactJob3539]
theorem raw21_compact_checked_95 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup95=true := by decide +kernel
#print axioms raw21_compact_checked_95
end FullTurnCertificate
