import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup16 : List (PooledRefinementJob 51) := [raw21CompactJob73,raw21CompactJob74,raw21CompactJob75,raw21CompactJob76]
theorem raw21_compact_checked_16 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup16=true := by decide +kernel
#print axioms raw21_compact_checked_16
end FullTurnCertificate
