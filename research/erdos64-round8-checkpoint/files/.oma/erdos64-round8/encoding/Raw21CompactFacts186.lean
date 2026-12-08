import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup186 : List (PooledRefinementJob 51) := [raw21CompactJob6194,raw21CompactJob6211,raw21CompactJob6228,raw21CompactJob6241]
theorem raw21_compact_checked_186 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup186=true := by decide +kernel
#print axioms raw21_compact_checked_186
end FullTurnCertificate
