import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup39 : List (PooledRefinementJob 51) := [raw21CompactJob178,raw21CompactJob179,raw21CompactJob180,raw21CompactJob181]
theorem raw21_compact_checked_39 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup39=true := by decide +kernel
#print axioms raw21_compact_checked_39
end FullTurnCertificate
