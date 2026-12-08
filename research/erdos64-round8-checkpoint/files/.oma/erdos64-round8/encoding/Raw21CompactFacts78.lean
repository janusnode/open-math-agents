import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup78 : List (PooledRefinementJob 51) := [raw21CompactJob1730,raw21CompactJob1757,raw21CompactJob1774,raw21CompactJob1807]
theorem raw21_compact_checked_78 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup78=true := by decide +kernel
#print axioms raw21_compact_checked_78
end FullTurnCertificate
