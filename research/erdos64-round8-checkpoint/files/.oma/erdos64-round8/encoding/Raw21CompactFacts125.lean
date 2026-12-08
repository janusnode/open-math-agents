import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup125 : List (PooledRefinementJob 51) := [raw21CompactJob3662,raw21CompactJob3663,raw21CompactJob3664,raw21CompactJob3665]
theorem raw21_compact_checked_125 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup125=true := by decide +kernel
#print axioms raw21_compact_checked_125
end FullTurnCertificate
