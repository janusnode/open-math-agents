import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup101 : List (PooledRefinementJob 51) := [raw21CompactJob3560,raw21CompactJob3561,raw21CompactJob3562,raw21CompactJob3563]
theorem raw21_compact_checked_101 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup101=true := by decide +kernel
#print axioms raw21_compact_checked_101
end FullTurnCertificate
