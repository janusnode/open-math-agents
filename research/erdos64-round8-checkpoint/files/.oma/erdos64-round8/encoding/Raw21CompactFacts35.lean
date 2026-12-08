import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup35 : List (PooledRefinementJob 51) := [raw21CompactJob150,raw21CompactJob151,raw21CompactJob152,raw21CompactJob153]
theorem raw21_compact_checked_35 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup35=true := by decide +kernel
#print axioms raw21_compact_checked_35
end FullTurnCertificate
