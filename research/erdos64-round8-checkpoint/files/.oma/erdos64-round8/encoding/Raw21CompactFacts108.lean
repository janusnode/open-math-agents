import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup108 : List (PooledRefinementJob 51) := [raw21CompactJob3589,raw21CompactJob3590,raw21CompactJob3591,raw21CompactJob3592]
theorem raw21_compact_checked_108 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup108=true := by decide +kernel
#print axioms raw21_compact_checked_108
end FullTurnCertificate
