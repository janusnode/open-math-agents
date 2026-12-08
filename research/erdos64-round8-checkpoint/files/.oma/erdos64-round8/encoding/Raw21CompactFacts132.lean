import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup132 : List (PooledRefinementJob 51) := [raw21CompactJob3690,raw21CompactJob3691,raw21CompactJob3692,raw21CompactJob3693]
theorem raw21_compact_checked_132 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup132=true := by decide +kernel
#print axioms raw21_compact_checked_132
end FullTurnCertificate
