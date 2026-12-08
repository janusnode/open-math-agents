import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup106 : List (PooledRefinementJob 51) := [raw21CompactJob3580,raw21CompactJob3581,raw21CompactJob3582,raw21CompactJob3583]
theorem raw21_compact_checked_106 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup106=true := by decide +kernel
#print axioms raw21_compact_checked_106
end FullTurnCertificate
