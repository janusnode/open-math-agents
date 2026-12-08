import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup121 : List (PooledRefinementJob 51) := [raw21CompactJob3641,raw21CompactJob3642,raw21CompactJob3643,raw21CompactJob3644]
theorem raw21_compact_checked_121 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup121=true := by decide +kernel
#print axioms raw21_compact_checked_121
end FullTurnCertificate
