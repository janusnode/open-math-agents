import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup117 : List (PooledRefinementJob 51) := [raw21CompactJob3625,raw21CompactJob3626,raw21CompactJob3627,raw21CompactJob3628]
theorem raw21_compact_checked_117 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup117=true := by decide +kernel
#print axioms raw21_compact_checked_117
end FullTurnCertificate
