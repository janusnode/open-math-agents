import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup122 : List (PooledRefinementJob 51) := [raw21CompactJob3650,raw21CompactJob3651,raw21CompactJob3652,raw21CompactJob3653]
theorem raw21_compact_checked_122 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup122=true := by decide +kernel
#print axioms raw21_compact_checked_122
end FullTurnCertificate
