import Raw21CompactBindings
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw21CompactGroup102 : List (PooledRefinementJob 51) := [raw21CompactJob3564,raw21CompactJob3565,raw21CompactJob3566,raw21CompactJob3567]
theorem raw21_compact_checked_102 :
    checkPooledRefinementJobs raw21EdgeValues raw21ChunkTargets raw21PooledWords
      raw21ChunkPrune raw21CompactGroup102=true := by decide +kernel
#print axioms raw21_compact_checked_102
end FullTurnCertificate
