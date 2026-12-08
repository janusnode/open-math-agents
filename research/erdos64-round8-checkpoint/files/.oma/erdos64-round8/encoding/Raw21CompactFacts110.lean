import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup110 : List (PooledRefinementJob 51) := [raw21CompactJob3597,raw21CompactJob3598,raw21CompactJob3599,raw21CompactJob3600]
theorem raw21_compact_checked_110 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup110=true := by decide +kernel
#print axioms raw21_compact_checked_110
end FullTurnCertificate
