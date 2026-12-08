import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup55 : List (PooledRefinementJob 51) := [raw21CompactJob282,raw21CompactJob283,raw21CompactJob284,raw21CompactJob285]
theorem raw21_compact_checked_55 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup55=true := by decide +kernel
#print axioms raw21_compact_checked_55
end FullTurnCertificate
