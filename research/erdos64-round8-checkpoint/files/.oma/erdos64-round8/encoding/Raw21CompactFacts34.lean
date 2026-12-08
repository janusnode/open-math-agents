import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup34 : List (PooledRefinementJob 51) := [raw21CompactJob146,raw21CompactJob147,raw21CompactJob148,raw21CompactJob149]
theorem raw21_compact_checked_34 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup34=true := by decide +kernel
#print axioms raw21_compact_checked_34
end FullTurnCertificate
