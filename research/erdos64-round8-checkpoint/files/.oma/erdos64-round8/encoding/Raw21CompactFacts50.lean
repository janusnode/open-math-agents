import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup50 : List (PooledRefinementJob 51) := [raw21CompactJob222,raw21CompactJob223,raw21CompactJob224,raw21CompactJob225]
theorem raw21_compact_checked_50 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup50=true := by decide +kernel
#print axioms raw21_compact_checked_50
end FullTurnCertificate
