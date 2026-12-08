import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup140 : List (PooledRefinementJob 51) := [raw21CompactJob3723,raw21CompactJob3724,raw21CompactJob3725,raw21CompactJob3726]
theorem raw21_compact_checked_140 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup140=true := by decide +kernel
#print axioms raw21_compact_checked_140
end FullTurnCertificate
