import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup14 : List (PooledRefinementJob 51) := [raw21CompactJob65,raw21CompactJob66,raw21CompactJob67,raw21CompactJob68]
theorem raw21_compact_checked_14 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup14=true := by decide +kernel
#print axioms raw21_compact_checked_14
end FullTurnCertificate
