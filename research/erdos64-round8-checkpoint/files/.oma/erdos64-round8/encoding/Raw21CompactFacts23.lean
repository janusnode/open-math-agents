import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup23 : List (PooledRefinementJob 51) := [raw21CompactJob102,raw21CompactJob103,raw21CompactJob104,raw21CompactJob105]
theorem raw21_compact_checked_23 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup23=true := by decide +kernel
#print axioms raw21_compact_checked_23
end FullTurnCertificate
