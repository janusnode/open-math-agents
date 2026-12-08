import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup99 : List (PooledRefinementJob 51) := [raw21CompactJob3552,raw21CompactJob3553,raw21CompactJob3554,raw21CompactJob3555]
theorem raw21_compact_checked_99 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup99=true := by decide +kernel
#print axioms raw21_compact_checked_99
end FullTurnCertificate
