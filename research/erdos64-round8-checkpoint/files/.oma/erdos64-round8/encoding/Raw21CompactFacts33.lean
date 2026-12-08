import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup33 : List (PooledRefinementJob 51) := [raw21CompactJob142,raw21CompactJob143,raw21CompactJob144,raw21CompactJob145]
theorem raw21_compact_checked_33 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup33=true := by decide +kernel
#print axioms raw21_compact_checked_33
end FullTurnCertificate
