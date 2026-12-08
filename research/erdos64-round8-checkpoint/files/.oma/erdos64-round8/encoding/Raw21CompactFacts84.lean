import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup84 : List (PooledRefinementJob 51) := [raw21CompactJob2502,raw21CompactJob2531,raw21CompactJob2559,raw21CompactJob2586]
theorem raw21_compact_checked_84 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup84=true := by decide +kernel
#print axioms raw21_compact_checked_84
end FullTurnCertificate
