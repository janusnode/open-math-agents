import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup103 : List (PooledRefinementJob 51) := [raw21CompactJob3568,raw21CompactJob3569,raw21CompactJob3570,raw21CompactJob3571]
theorem raw21_compact_checked_103 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup103=true := by decide +kernel
#print axioms raw21_compact_checked_103
end FullTurnCertificate
