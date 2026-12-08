import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup187 : List (PooledRefinementJob 51) := [raw21CompactJob6251,raw21CompactJob6264,raw21CompactJob6269,raw21CompactJob6279]
theorem raw21_compact_checked_187 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup187=true := by decide +kernel
#print axioms raw21_compact_checked_187
end FullTurnCertificate
