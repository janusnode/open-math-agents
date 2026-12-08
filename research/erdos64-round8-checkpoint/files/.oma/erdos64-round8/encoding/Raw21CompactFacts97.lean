import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup97 : List (PooledRefinementJob 51) := [raw21CompactJob3544,raw21CompactJob3545,raw21CompactJob3546,raw21CompactJob3547]
theorem raw21_compact_checked_97 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup97=true := by decide +kernel
#print axioms raw21_compact_checked_97
end FullTurnCertificate
