import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup128 : List (PooledRefinementJob 51) := [raw21CompactJob3674,raw21CompactJob3675,raw21CompactJob3676,raw21CompactJob3677]
theorem raw21_compact_checked_128 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup128=true := by decide +kernel
#print axioms raw21_compact_checked_128
end FullTurnCertificate
