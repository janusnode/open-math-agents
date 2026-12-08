import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup134 : List (PooledRefinementJob 51) := [raw21CompactJob3698,raw21CompactJob3699,raw21CompactJob3700,raw21CompactJob3701]
theorem raw21_compact_checked_134 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup134=true := by decide +kernel
#print axioms raw21_compact_checked_134
end FullTurnCertificate
