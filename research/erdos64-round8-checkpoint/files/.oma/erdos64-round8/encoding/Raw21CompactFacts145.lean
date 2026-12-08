import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup145 : List (PooledRefinementJob 51) := [raw21CompactJob3743,raw21CompactJob3744,raw21CompactJob3745,raw21CompactJob3746]
theorem raw21_compact_checked_145 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup145=true := by decide +kernel
#print axioms raw21_compact_checked_145
end FullTurnCertificate
