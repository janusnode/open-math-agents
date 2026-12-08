import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup98 : List (PooledRefinementJob 51) := [raw21CompactJob3548,raw21CompactJob3549,raw21CompactJob3550,raw21CompactJob3551]
theorem raw21_compact_checked_98 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup98=true := by decide +kernel
#print axioms raw21_compact_checked_98
end FullTurnCertificate
