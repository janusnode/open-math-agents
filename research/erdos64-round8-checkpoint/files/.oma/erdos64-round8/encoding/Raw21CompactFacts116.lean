import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup116 : List (PooledRefinementJob 51) := [raw21CompactJob3621,raw21CompactJob3622,raw21CompactJob3623,raw21CompactJob3624]
theorem raw21_compact_checked_116 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup116=true := by decide +kernel
#print axioms raw21_compact_checked_116
end FullTurnCertificate
