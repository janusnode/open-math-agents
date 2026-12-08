import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup76 : List (PooledRefinementJob 51) := [raw21CompactJob1485,raw21CompactJob1524,raw21CompactJob1540,raw21CompactJob1568]
theorem raw21_compact_checked_76 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup76=true := by decide +kernel
#print axioms raw21_compact_checked_76
end FullTurnCertificate
