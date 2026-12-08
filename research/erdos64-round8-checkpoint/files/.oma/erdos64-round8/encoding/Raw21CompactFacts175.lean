import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup175 : List (PooledRefinementJob 51) := [raw21CompactJob5138,raw21CompactJob5149,raw21CompactJob5172,raw21CompactJob5183]
theorem raw21_compact_checked_175 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup175=true := by decide +kernel
#print axioms raw21_compact_checked_175
end FullTurnCertificate
