import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup88 : List (PooledRefinementJob 51) := [raw21CompactJob3045,raw21CompactJob3085,raw21CompactJob3090,raw21CompactJob3136]
theorem raw21_compact_checked_88 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup88=true := by decide +kernel
#print axioms raw21_compact_checked_88
end FullTurnCertificate
