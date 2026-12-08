import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup160 : List (PooledRefinementJob 51) := [raw21CompactJob4535,raw21CompactJob4536,raw21CompactJob4537,raw21CompactJob4538]
theorem raw21_compact_checked_160 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup160=true := by decide +kernel
#print axioms raw21_compact_checked_160
end FullTurnCertificate
