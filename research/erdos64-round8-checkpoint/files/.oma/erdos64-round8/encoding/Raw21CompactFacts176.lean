import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup176 : List (PooledRefinementJob 51) := [raw21CompactJob5206,raw21CompactJob5223,raw21CompactJob5232,raw21CompactJob5257]
theorem raw21_compact_checked_176 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup176=true := by decide +kernel
#print axioms raw21_compact_checked_176
end FullTurnCertificate
