import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup151 : List (PooledRefinementJob 51) := [raw21CompactJob3972,raw21CompactJob4056,raw21CompactJob4063,raw21CompactJob4070]
theorem raw21_compact_checked_151 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup151=true := by decide +kernel
#print axioms raw21_compact_checked_151
end FullTurnCertificate
