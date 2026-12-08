import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup91 : List (PooledRefinementJob 51) := [raw21CompactJob3395,raw21CompactJob3425,raw21CompactJob3472,raw21CompactJob3523]
theorem raw21_compact_checked_91 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup91=true := by decide +kernel
#print axioms raw21_compact_checked_91
end FullTurnCertificate
