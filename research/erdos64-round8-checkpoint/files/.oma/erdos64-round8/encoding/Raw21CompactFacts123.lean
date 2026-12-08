import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup123 : List (PooledRefinementJob 51) := [raw21CompactJob3654,raw21CompactJob3655,raw21CompactJob3656,raw21CompactJob3657]
theorem raw21_compact_checked_123 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup123=true := by decide +kernel
#print axioms raw21_compact_checked_123
end FullTurnCertificate
