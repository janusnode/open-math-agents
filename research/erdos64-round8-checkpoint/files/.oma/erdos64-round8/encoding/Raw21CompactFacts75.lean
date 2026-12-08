import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup75 : List (PooledRefinementJob 51) := [raw21CompactJob1333,raw21CompactJob1386,raw21CompactJob1409,raw21CompactJob1462]
theorem raw21_compact_checked_75 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup75=true := by decide +kernel
#print axioms raw21_compact_checked_75
end FullTurnCertificate
