import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup109 : List (PooledRefinementJob 51) := [raw21CompactJob3593,raw21CompactJob3594,raw21CompactJob3595,raw21CompactJob3596]
theorem raw21_compact_checked_109 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup109=true := by decide +kernel
#print axioms raw21_compact_checked_109
end FullTurnCertificate
