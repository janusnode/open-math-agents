import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup1 : List (PooledRefinementJob 51) := [raw21CompactJob13,raw21CompactJob14,raw21CompactJob15,raw21CompactJob16]
theorem raw21_compact_checked_1 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup1=true := by decide +kernel
#print axioms raw21_compact_checked_1
end FullTurnCertificate
