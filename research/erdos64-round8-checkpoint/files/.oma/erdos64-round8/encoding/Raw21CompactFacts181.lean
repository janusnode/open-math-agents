import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup181 : List (PooledRefinementJob 51) := [raw21CompactJob5690,raw21CompactJob5729,raw21CompactJob5768,raw21CompactJob5792]
theorem raw21_compact_checked_181 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup181=true := by decide +kernel
#print axioms raw21_compact_checked_181
end FullTurnCertificate
