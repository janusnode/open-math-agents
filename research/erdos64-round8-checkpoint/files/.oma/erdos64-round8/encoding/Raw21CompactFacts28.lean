import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup28 : List (PooledRefinementJob 51) := [raw21CompactJob122,raw21CompactJob123,raw21CompactJob124,raw21CompactJob125]
theorem raw21_compact_checked_28 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup28=true := by decide +kernel
#print axioms raw21_compact_checked_28
end FullTurnCertificate
