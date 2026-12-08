import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup167 : List (PooledRefinementJob 51) := [raw21CompactJob4563,raw21CompactJob4564,raw21CompactJob4565,raw21CompactJob4566]
theorem raw21_compact_checked_167 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup167=true := by decide +kernel
#print axioms raw21_compact_checked_167
end FullTurnCertificate
