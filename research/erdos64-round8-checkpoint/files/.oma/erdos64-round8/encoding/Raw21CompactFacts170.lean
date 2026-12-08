import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup170 : List (PooledRefinementJob 51) := [raw21CompactJob4620,raw21CompactJob4623,raw21CompactJob4661,raw21CompactJob4680]
theorem raw21_compact_checked_170 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup170=true := by decide +kernel
#print axioms raw21_compact_checked_170
end FullTurnCertificate
