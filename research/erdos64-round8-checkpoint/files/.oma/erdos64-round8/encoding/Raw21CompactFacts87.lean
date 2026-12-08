import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup87 : List (PooledRefinementJob 51) := [raw21CompactJob2912,raw21CompactJob2956,raw21CompactJob2996,raw21CompactJob3001]
theorem raw21_compact_checked_87 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup87=true := by decide +kernel
#print axioms raw21_compact_checked_87
end FullTurnCertificate
