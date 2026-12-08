import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup169 : List (PooledRefinementJob 51) := [raw21CompactJob4571,raw21CompactJob4572,raw21CompactJob4573,raw21CompactJob4574]
theorem raw21_compact_checked_169 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup169=true := by decide +kernel
#print axioms raw21_compact_checked_169
end FullTurnCertificate
