import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup9 : List (PooledRefinementJob 51) := [raw21CompactJob45,raw21CompactJob46,raw21CompactJob47,raw21CompactJob48]
theorem raw21_compact_checked_9 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup9=true := by decide +kernel
#print axioms raw21_compact_checked_9
end FullTurnCertificate
