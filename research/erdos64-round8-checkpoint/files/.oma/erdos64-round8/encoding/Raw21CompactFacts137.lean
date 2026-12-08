import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup137 : List (PooledRefinementJob 51) := [raw21CompactJob3711,raw21CompactJob3712,raw21CompactJob3713,raw21CompactJob3714]
theorem raw21_compact_checked_137 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup137=true := by decide +kernel
#print axioms raw21_compact_checked_137
end FullTurnCertificate
