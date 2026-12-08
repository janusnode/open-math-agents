import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup142 : List (PooledRefinementJob 51) := [raw21CompactJob3731,raw21CompactJob3732,raw21CompactJob3733,raw21CompactJob3734]
theorem raw21_compact_checked_142 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup142=true := by decide +kernel
#print axioms raw21_compact_checked_142
end FullTurnCertificate
