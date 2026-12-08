import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup85 : List (PooledRefinementJob 51) := [raw21CompactJob2616,raw21CompactJob2642,raw21CompactJob2691,raw21CompactJob2742]
theorem raw21_compact_checked_85 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup85=true := by decide +kernel
#print axioms raw21_compact_checked_85
end FullTurnCertificate
