import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup153 : List (PooledRefinementJob 51) := [raw21CompactJob4162,raw21CompactJob4175,raw21CompactJob4180,raw21CompactJob4190]
theorem raw21_compact_checked_153 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup153=true := by decide +kernel
#print axioms raw21_compact_checked_153
end FullTurnCertificate
