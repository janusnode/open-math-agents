import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup184 : List (PooledRefinementJob 51) := [raw21CompactJob5966,raw21CompactJob6002,raw21CompactJob6038,raw21CompactJob6058]
theorem raw21_compact_checked_184 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup184=true := by decide +kernel
#print axioms raw21_compact_checked_184
end FullTurnCertificate
